# Sharing closed table inputs in Gather witness construction

W22.I28 | stage 2 | astra-w22 | high runtime risk | portalias1 on e5218de4e | 0 μG | bytes pending | 0 CPU credit

## Observations

In portalias1 the first-column Quad10, Quad20 and Quad30 processes timed out at 3600 s with exit 124. They used 3461.40, 3479.13 and 3522.16 CPU seconds respectively, each below 926000000 B peak. Quad00 completed at 1509.98 CPU s. The 18 completed positive-column Quad01 through Quad26 files with last digit nonzero used 6.61 to 43.50 s each. This suggests a problem specific to the zero column. There is no per-phase trace for the failed processes.

## Candidate and equality

For each fixed b, put P = FastRows.packed b and Q = FastEnd.projectAll b. In the source computation of gatherData, cnt reads only P and its indices. fastMass reads only Q and its indices. The recursive sum has four ranges of ten values. Evaluating either closed table inside a per-index function risks rebuilding it thousands of times. Pass the two values once to a candidate helper before iterating. Use the same inputs and component order as gatherData, with no change to the execution specification.

Proposed signature in Alias29.PairLite

```lean
def gatherWithTables (u b e l p q : Nat) : TagQuad
def gatherCached (u b e l : Nat) : TagQuad :=
  gatherWithTables u b e l (FastRows.packed b) (FastEnd.projectAll b)
```

Substitute the actual P and Q into the helper. Unfolding chunk and projChunk gives the identical shifts and remainders. Consequently its local cnt and mass functions agree pointwise with cnt and fastMass, including the zero product branch. Substituting in center and the four offers gives the same values. Hence calcTerm agrees, including its freeAt invocation. For fixed b and G, the nested totals agree by repeated congruence of total on pointwise equal arguments. The condition on orientation and the argument of series are unchanged. The freeAt test, truncation to Nat, tag selection, eight additions and three tag reads then agree in the same order. Pairing the four Bool cases in false-false, false-true, true-false, true-true order gives the original TagQuad.

This argument only predicts the candidate. For example the goal remains

```lean
theorem packet100_ok (i o : Bool) : agrees 16 1 0 0 i o (packet100 i o) := by
  cases i <;> cases o <;> decide +kernel
```

For each input pair the kernel decides the original three equalities against get at tags 0, 1 and 2. No equality about the candidate evaluator is used as a premise. A bad triple cannot satisfy these checks. The packet remains a trio, so its values at other tags continue to equal its third component. Keep all existing theorem statements and proof bodies byte-identical. Only the eval% arguments in the six first-column modules change. No new theorem is needed. The kernel still incurs the full cost of the original check. A separate queue probe must determine whether caching the candidate is enough.

## Candidate implementation

The dedicated GatherCache2752 module imports ShrinkGather2752. This keeps the 36 positive-column files and their imports untouched. Only the six zero-column modules import the new helper. Reversing the import change and the 42 substitutions from gatherData to gatherCached restores those six files byte for byte. All 42 checks and print commands remain. The seven changed Lean sources pass leanscan. Raw Lean delta +4568 B, no measured saving yet. Compare Quad10 against the timeout first, then check all six modules and their GatherIndex callers.
