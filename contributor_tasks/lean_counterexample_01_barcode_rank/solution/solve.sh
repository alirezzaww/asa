#!/bin/bash
set -euo pipefail

cat > /app/Solution.lean <<'EOF'
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

structure myBar where
  birth : Int
  death : Int
  valid : birth < death

abbrev myBarcode := List myBar

abbrev NegativeRankWitness := myBarcode × Int × Int × Nat

structure searchInput where
  barcode : myBarcode
  i : Int
  j : Int

def myBarcodeRank (B : myBarcode) (i j : Int) : Nat :=
  match B with
  | [] => 0
  | b :: Bs => (if b.birth ≤ i ∧ j < b.death then 1 else 0) + myBarcodeRank Bs i j

def boundedEndpoints : List Int :=
  [(-2 : Int), -1, 0, 1, 2]

def candidateBars : List myBar :=
  boundedEndpoints.bind fun birth =>
    boundedEndpoints.bind fun death =>
      if h : birth < death then
        [⟨birth, death, h⟩]
      else
        []

def barcodesUpToLengthThree : List myBarcode :=
  let length0 : List myBarcode := [[]]
  let length1 : List myBarcode := candidateBars.map fun b => [b]
  let length2 : List myBarcode :=
    candidateBars.bind fun b1 =>
      candidateBars.map fun b2 => [b1, b2]
  let length3 : List myBarcode :=
    candidateBars.bind fun b1 =>
      candidateBars.bind fun b2 =>
        candidateBars.map fun b3 => [b1, b2, b3]
  length0 ++ length1 ++ length2 ++ length3

def searchInputs : List searchInput :=
  barcodesUpToLengthThree.bind fun B =>
    boundedEndpoints.bind fun i =>
      boundedEndpoints.map fun j =>
        { barcode := B, i := i, j := j }

def negativeRankChecker (B : myBarcode) (i j : Int) : Bool :=
  decide ((myBarcodeRank B i j : Int) < 0)

def searchInputWitness (x : searchInput) : NegativeRankWitness :=
  (x.barcode, x.i, x.j, myBarcodeRank x.barcode x.i x.j)

def isNegativeRankWitness (w : NegativeRankWitness) : Prop :=
  match w with
  | (B, i, j, r) => myBarcodeRank B i j = r ∧ (r : Int) < 0

def findNegativeRankCounterexampleAux (xs : List searchInput) : Option NegativeRankWitness :=
  match xs with
  | [] => none
  | x :: xs =>
      if negativeRankChecker x.barcode x.i x.j then
        some (searchInputWitness x)
      else
        findNegativeRankCounterexampleAux xs

def findNegativeRankCounterexample : Option NegativeRankWitness :=
  findNegativeRankCounterexampleAux searchInputs

theorem myBarcodeRank_nonnegative (B : myBarcode) (i j : Int) :
    0 ≤ (myBarcodeRank B i j : Int) := by
  exact Int.natCast_nonneg _

theorem negativeRankChecker_spec (B : myBarcode) (i j : Int) :
    negativeRankChecker B i j = true ↔ ((myBarcodeRank B i j : Int) < 0) := by
  simp [negativeRankChecker]

theorem searchInputWitness_checker (x : searchInput) :
    isNegativeRankWitness (searchInputWitness x) ↔ negativeRankChecker x.barcode x.i x.j = true := by
  simp [searchInputWitness, isNegativeRankWitness, negativeRankChecker_spec]

theorem findNegativeRankCounterexampleAux_sound (xs : List searchInput) :
    match findNegativeRankCounterexampleAux xs with
    | none => True
    | some w => isNegativeRankWitness w := by
  induction xs with
  | nil =>
      simp [findNegativeRankCounterexampleAux]
  | cons x xs ih =>
      by_cases hneg : negativeRankChecker x.barcode x.i x.j
      · have hlt : ((myBarcodeRank x.barcode x.i x.j : Int) < 0) :=
          (negativeRankChecker_spec x.barcode x.i x.j).1 hneg
        simp [findNegativeRankCounterexampleAux, hneg, searchInputWitness, isNegativeRankWitness, hlt]
      · simpa [findNegativeRankCounterexampleAux, hneg] using ih

theorem negativeRankChecker_eq_false (B : myBarcode) (i j : Int) :
    negativeRankChecker B i j = false := by
  have hnot : ¬ ((myBarcodeRank B i j : Int) < 0) := by
    exact not_lt.mpr (myBarcodeRank_nonnegative B i j)
  simp [negativeRankChecker, hnot]

theorem findNegativeRankCounterexampleAux_eq_none (xs : List searchInput) :
    findNegativeRankCounterexampleAux xs = none := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      have hfalse : negativeRankChecker x.barcode x.i x.j = false :=
        negativeRankChecker_eq_false x.barcode x.i x.j
      simp [findNegativeRankCounterexampleAux, hfalse, ih]

theorem findNegativeRankCounterexample_sound :
    match findNegativeRankCounterexample with
    | none => True
    | some w => isNegativeRankWitness w := by
  simpa [findNegativeRankCounterexample] using
    findNegativeRankCounterexampleAux_sound searchInputs

theorem findNegativeRankCounterexample_eq_none :
    findNegativeRankCounterexample = none := by
  simpa [findNegativeRankCounterexample] using
    findNegativeRankCounterexampleAux_eq_none searchInputs
EOF

echo "Wrote /app/Solution.lean"
