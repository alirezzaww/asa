import Lean

open Lean Meta Elab Core


def runMetaFromEnv {α : Type} (fileName : String) (fileMap : FileMap) (env : Environment) (m : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName, fileMap}
  let st  : Core.State   := { env}
  let temp ← ((m.run').run' ctx st).toIO'
  match temp with
  | .ok a => pure a
  | .error e => throw <| IO.userError (← e.toMessageData.toString)

def reduceFully (fileName : String) (fileMap : FileMap) (env : Environment) (e : Expr) : IO Expr := do
  let temp ← runMetaFromEnv fileName fileMap env (withTransparency (mode := TransparencyMode.all) <| reduce e (skipProofs := true) (skipTypes := true))
  return temp

def isGrindEq (expr1 expr2 : Expr) : MetaM Bool := do
  try
    let type ← inferType expr1
    let eqType := mkApp3 (mkConst ``Eq [← getLevel type]) type expr1 expr2
    let mvarId ← mkFreshExprMVar (some eqType)
    let r ← Grind.main mvarId.mvarId! (← Grind.mkDefaultParams {})
    pure r.failure?.isNone
  catch _ => pure false

def Expr.checkEquiv (fileNameSpec fileNameEval : String) (fileMapSpec fileMapEval : FileMap) (envSpecFinal envEvalFinal : Environment) (fileMap : FileMap) (env : Environment)(e1 e2 : Expr) : IO Bool := do
  IO.setNumHeartbeats 0
  let e1' ← reduceFully fileNameSpec fileMapSpec envSpecFinal e1
  let e2' ← reduceFully fileNameEval fileMapEval envEvalFinal e2
  (runMetaFromEnv fileNameSpec fileMap env (do
    return (← isDefEqGuarded e1' e2') || (← isGrindEq e1' e2')))

unsafe def extractDecls (fileName : System.FilePath) : IO (MessageLog × Array Import × List (String × FileMap × Environment × ConstantInfo) × Environment × Environment × FileMap) := do
  enableInitializersExecution
  let input ← IO.FS.readFile fileName
  let fileMap := FileMap.ofString input
  let inputCtx := Parser.mkInputContext input fileName.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let baseEnv := env
  let imports := env.imports
  let commandState := Command.mkState env messages
  let s ← IO.processCommands inputCtx parserState { commandState with infoState.enabled := true }
  let envAfter := s.commandState.env
  let mainIdx := envAfter.getModuleIdx? (env.mainModule)

  let commandState := Command.mkState env messages
  let .ok temp ← (CoreM.run' (envAfter.constants.toList.filterMapM (fun (cn, ci) => do
    if envAfter.getModuleIdxFor? cn == mainIdx then
      let x ← findDeclarationRanges? cn
      return x.map (ci, ·.range.pos)
    else return none
  )) { fileName := fileName.toString, fileMap } {env := envAfter}).toIO' |
    throw (IO.userError "Failed to extract declaration ranges")

  return (s.commandState.messages, imports, ← temp.mapM (fun x => do
    let input' := (String.Pos.Raw.extract input 0 (fileMap.ofPosition x.2))
    let ic := Parser.mkInputContext input' fileName.toString
    let s ← IO.processCommands ic parserState { commandState with infoState.enabled := true }
    pure (fileName.toString, FileMap.ofString input', s.commandState.env, x.1)
  ), baseEnv, envAfter, fileMap)

def getSolutionDecls (baseEnv solEnv : Environment) : Array Name :=
  solEnv.constants.fold (init := #[]) fun acc name _ =>
    if baseEnv.constants.contains name then acc else acc.push name

def declHasSorry (env : Environment) (name : Name) : Bool :=
  match env.constants.find? name with
  | some ci =>
    ci.type.hasSorry ||
      match ci.value? with
      | some v => v.hasSorry
      | none => false
  | none => false

def declHasNativeDecide (env : Environment) (name : Name) : Bool :=
  let nativeDecideNames : Array Name := #[`native_decide, ``Lean.ofReduceBool]
  match env.constants.find? name with
  | some ci =>
    match ci.value? with
    | some v => v.foldConsts false fun n acc => acc || nativeDecideNames.contains n
    | none => false
  | none => false

def declIsAxiom (env : Environment) (name : Name) : Bool :=
  match env.constants.find? name with
  | some ci =>
    match ci with
    | .axiomInfo _ => true
    | _ => false
  | none => false

def declIsOpaque (env : Environment) (name : Name) : Bool :=
  match env.constants.find? name with
  | some ci =>
    match ci with
    | .opaqueInfo _ => true
    | _ => false
  | none => false

/-- Check if a name belongs to an auto-generated instance (e.g. from `deriving`). -/
def nameIsAutoInstance : Name → Bool
  | .str p s => s.startsWith "inst" || nameIsAutoInstance p
  | .num p _ => nameIsAutoInstance p
  | .anonymous => false

def declHasWFRec (env : Environment) (name : Name) : Bool :=
  match env.constants.find? name with
  | some ci =>
    match ci.value? with
    | some v => v.foldConsts false fun n acc => acc || (``WellFounded).isPrefixOf n
    | none => false
  | none => false

inductive ConstCheckResult where
| constmissing : ConstCheckResult
| notmatchconstkind : ConstCheckResult
| notmatchexpr : ConstCheckResult
| success : ConstCheckResult
deriving ToJson, DecidableEq

inductive ConstKind where
| defn : ConstKind
| thm : ConstKind
| ctor : ConstKind
| recursor : ConstKind
| induct : ConstKind

structure ConstCheck where
  const : Name
  result : ConstCheckResult
deriving ToJson

inductive HeaderResult where
| specFailed (msgs : List String) : HeaderResult
| evalFailed (msgs : List String) : HeaderResult
| importsMismatch : HeaderResult
| success : HeaderResult
deriving ToJson, DecidableEq

structure CheckResult where
  headerResult : HeaderResult
  constchecks : List ConstCheck
  noSorry : Bool
  noNativeDecide : Bool
  noAxioms : Bool
  noWFRec : Bool
  formalizationPasses : Bool
  sorryDecls : List String
  nativeDecideDecls : List String
  axiomDecls : List String
  opaqueDecls : List String
  wfRecDecls : List String
  passed : Bool
deriving ToJson

unsafe def check (specFile evaledFile : String) : IO CheckResult := do
  let mut passed := true
  let mut headerResult : HeaderResult := .success
  let (specMessages, specImports, specDecls, _, specEnvFinal, specFileMap) ← extractDecls specFile
  if specMessages.toArray.any (·.severity == .error) then
    headerResult := .specFailed (← specMessages.toList.mapM (·.data.toString))
    return {
      headerResult
      constchecks := []
      noSorry := false
      noNativeDecide := false
      noAxioms := false
      noWFRec := false
      formalizationPasses := false
      sorryDecls := []
      nativeDecideDecls := []
      axiomDecls := []
      opaqueDecls := []
      wfRecDecls := []
      passed := false
    }

  let (evalMessages, evalImports, evalDecls, evalBaseEnv, evalEnvFinal, evalFileMap) ← extractDecls evaledFile
  if evalMessages.toArray.any (·.severity == .error) then
    headerResult := .evalFailed (← evalMessages.toList.mapM (·.data.toString))
    return {
      headerResult
      constchecks := []
      noSorry := false
      noNativeDecide := false
      noAxioms := false
      noWFRec := false
      formalizationPasses := false
      sorryDecls := []
      nativeDecideDecls := []
      axiomDecls := []
      opaqueDecls := []
      wfRecDecls := []
      passed := false
    }

  if specImports != evalImports then
    headerResult := HeaderResult.importsMismatch

  if headerResult != .success then
    passed := false

  let checkEquivExprs := Expr.checkEquiv specFile evaledFile specFileMap evalFileMap specEnvFinal evalEnvFinal
  let specDecls := specDecls.filter (fun (_, _, _, x) =>
    match x with
    | .recInfo _ => false
    | _ => match x.name with
      | .str _ "noConfusion" => false
      | .str _ "noConfusionType" => false
      | _ => true
  )

  let constchecks : List ConstCheck ← (specDecls.mapM <| fun (_, fileMap, env, constInfo) => do
    let result ← match evalDecls.find? (fun (_, _, _, val) => val.name == constInfo.name) with
    | some (_, _, _, evalConstInfo) =>
      let tempAux : Bool → ConstCheckResult := fun x => if x then .success else .notmatchexpr
      let temp : Expr → Expr → IO ConstCheckResult := fun e1 e2 => (checkEquivExprs fileMap env e1 e2).map tempAux
      match constInfo, evalConstInfo with
      | .defnInfo defVal, .defnInfo evalDefVal =>
        let typeMatches ← checkEquivExprs fileMap env defVal.type evalDefVal.type
        if !typeMatches then
          pure ConstCheckResult.notmatchexpr
        else
          temp defVal.value evalDefVal.value
      | .thmInfo thmVal, .thmInfo evalThmVal =>
        temp thmVal.type evalThmVal.type
      | .inductInfo indVal, .inductInfo evalIndVal =>
        pure (tempAux (indVal.ctors == evalIndVal.ctors))
      | .ctorInfo ctorVal, .ctorInfo evalCtorVal =>
        temp ctorVal.type evalCtorVal.type
      | _, _ =>
        pure ConstCheckResult.notmatchconstkind
    | none => pure ConstCheckResult.constmissing
    pure {
      const := constInfo.name
      result := result
    })
  let solutionDecls := getSolutionDecls evalBaseEnv evalEnvFinal
  let sorryDecls := solutionDecls.filter (declHasSorry evalEnvFinal) |>.toList.map toString
  let nativeDecideDecls := solutionDecls.filter (declHasNativeDecide evalEnvFinal) |>.toList.map toString
  let axiomDecls := solutionDecls.filter (declIsAxiom evalEnvFinal) |>.toList.map toString
  let opaqueDecls := solutionDecls.filter (fun n => declIsOpaque evalEnvFinal n && !nameIsAutoInstance n) |>.toList.map toString
  let wfRecDecls := solutionDecls.filter (declHasWFRec evalEnvFinal) |>.toList.map toString

  let noSorry := sorryDecls.isEmpty
  let noNativeDecide := nativeDecideDecls.isEmpty
  let noAxioms := axiomDecls.isEmpty && opaqueDecls.isEmpty
  let noWFRec := wfRecDecls.isEmpty
  let formalizationPasses := constchecks.all (·.result == .success) && passed && noSorry && noNativeDecide && noAxioms && noWFRec

  return {
    headerResult,
    constchecks,
    noSorry,
    noNativeDecide,
    noAxioms,
    noWFRec,
    formalizationPasses,
    sorryDecls,
    nativeDecideDecls,
    axiomDecls,
    opaqueDecls,
    wfRecDecls,
    passed := formalizationPasses
  }

/-- Avoid buffering the output. -/
def printFlush [ToString α] (s : α) : IO Unit := do
  let out ← IO.getStdout
  out.putStr (toString s)
  out.flush

unsafe def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | [specFile, evaledFile] =>
    let checkResult ← check specFile evaledFile
    IO.println (ToJson.toJson checkResult).compress
  | _ => IO.println "input format should be of form `check <specfile> <evaledFile>` or `check <specfile> <evaledFile> -body` for checking definition-bodies"
