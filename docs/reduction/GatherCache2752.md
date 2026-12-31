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

## Positive columns in row 3

W22.I28 | stage 2 | high runtime risk | astra-w22 | 0 incremental μG and CPU credit

Later portalias1 logs show that the first 18 successful positive-column modules were an unrepresentative subset. Quad31 through Quad35 each exited 124 after 3600 wall seconds. Their CPU costs to termination were 3542.08, 3536.04, 3523.18, 3403.21 and 3260.44 seconds. Quad36 completed at 1998.31 CPU s with packet360_ok depending only on propext. All six use u = 64 and b = 1. The earlier successful rows use (16,0), (16,1) and (32,1). The start count for row 3 is one, compared to four, three and two. This affects which terms are nonzero. No timing attribution follows from the distinction alone.

Specialize the shared-input argument above to u = 64, b = 1, e from 1 through 6 and l from 0 through 6−e. Each table projection still has the same arguments and both Bool coordinates remain in the same order. There are 6+5+4+3+2+1 = 21 packets. In particular the declarations keep the form

```lean
theorem packet310_ok (i o : Bool) : agrees 64 1 1 0 i o (packet310 i o) := by
  cases i <;> cases o <;> decide +kernel
```

Only the candidate constructor and import change. The kernel checks all 84 Bool cases against the original get. The change adds 21 times two bytes in constructor names and saves one byte per import, for +36 B relative to the six zero-column repair. Probe Quad31 and Quad36 for censored and completed comparisons, respectively. The original jobs on 4c7caa031 cannot validate this extension.

## Positive columns in rows 4 and 5

Stage 2 high, W22.I28, astra-w22, +72 raw Lean B beyond 660cf97be, 0 incremental μG or CPU credit.

The priority checks passed Quad10 and Quad31. For Quad31 the old result was censored at 3600.08 wall seconds. The changed source completed in 149.19 real and 112.96 CPU seconds with peak RSS 3073097728 B. Each of packet310_ok through packet315_ok used only propext. Quad10 was a cache hit in that job, matching its earlier successful source and trace.

A structural risk remains for rows 4 and 5. The start count s is at least two for rows 0, 1 and 2. Then both low summands vanish and the reserved product vanishes if either of the first two mask bits is set. Otherwise the false role count is zero. Thus for e positive either the reserved product is zero or the low power is zero. The free test can bypass the nested cost sum. Row 3 has s = 1. Rows 4 and 5 have s = 0, so the same forced vanishing argument no longer applies. Also their radix values 1445 and 2025 exceed 255. This predicts risk only, without requiring a time bound or a nonzero assertion.

Use the first argument at (u,b) equal to (16,2) and (16,9), e from 1 to 6 and l from 0 to 6−e. Each tag and Boolean case again uses the same two inputs by substitution. The existing packet410_ok and packet510_ok goals for example remain

```lean
theorem packet410_ok (i o : Bool) : agrees 16 2 1 0 i o (packet410 i o)
theorem packet510_ok (i o : Bool) : agrees 16 9 1 0 i o (packet510 i o)
```

These are 42 additional unchanged theorem statements, each checked on four cases. Relative to 660cf97be the 42 constructor replacements cost 84 B and twelve import changes save 12 B. The two complete rows are independent of one another. Keep the earlier 18 successful positive-column modules untouched.
