Write `/app/Solution.lean` from scratch. It must begin with exactly the same import statements as `/app/GroundTruth.lean`, and `/app/GroundTruth.lean` is the authoritative specification for every declaration name, declaration kind, binder list, definition body, and theorem statement that must appear in the solution.

This is a Lean bounded-search task, not a standard abstract theorem-proving task. The core of the task is executable enumeration:
- finite barcode bars with integer births and deaths
- barcode rank computed as a count of bars covering `[i, j]`
- a bounded domain of endpoints, candidate bars, barcodes of length at most 3, and query points
- an explicit search for a counterexample where the computed rank is negative

The correct bounded-search result is that no counterexample exists, but the solution must implement the actual search logic and supporting definitions. Do not hardcode a fake final answer without the bounded enumeration and search definitions that the spec requires.

Do not use `sorry`, axioms, `native_decide`, `termination_by`, or `decreasing_by`. Stay fully computable and algorithmic where possible, and prove the lightweight search-centered theorems required by `/app/GroundTruth.lean`.
