# Source audit of late rank, chart and incomplete certificates

This audit covers L.4.4–6 at the checklist declaration revision
`0f2ed543ee`. It also checks the L.4.6 import repair at `b12e999b10`;
the repaired core is in integration revision `752b4c1cab`.

## L.4.4 — rank tables

**SOUND as stated by source inspection.**
`Uniform2752LateWeightedRankTables` defines `table0`, `table1`,
`table2` and `table8` and proves `checkTable b tableb = true` for
the four named values of `b`. Each proof uses `decide +kernel`.

The generator compresses consecutive equal entries of `choices b`
into multiplicities. Its first checker condition expands the run
list and tests equality with the original ordered list, including
multiplicity. Its second condition enumerates all sixteen indices in
each packed row and compares the decoded field with `fastBelow`.
The generator uses disjoint shifts of sixteen bits per field; the
checker tests the decoded values, which checks for any carry or
truncation that would change a field. It uses `fastBelow` as its
comparison function. Agreement with the underlying masked count is
the separate `Rank.fastBelow_eq` in
`Uniform2754LateWeightedHistogram`. The four checked declarations
have no proof premises and each has an axiom print. The rank table
module is the same blob at the checklist and integration revisions.

## L.4.5 — chart at index 40

**SOUND as stated by source inspection.** The exact declaration is
`Uniform2752NativeChart41Fast.audit41 : Audited 40 chart41`.
`Audited` checks entries on `degrees 40 = Icc 3 17` under
`j + a + r ≤ 28`. For `a + r > 4`, the array-facing definition
returns zero and `Census.cut4` gives zero in the target coefficient
because both due terms vanish. On the remaining entries,
`chart41_eq` checks the quotients and remainders for the index
`(j - 3) * 25 + a * 5 + r`. The first division recovers the degree
offset and the second recovers the two count indices. The degree
offset is below 15, and both `a + 1 < 6` and `r < 5`. The
array lookup reduces to the ceiling of the two rational moment terms
at scale `2^72`. `Census.Moments.lateEq` identifies that expression
with `Census.Packed.price`. All relevant branches of the matrix
domain are covered.

The proof of `audit41` and its direct helpers
`chart41_eq`, `Census.cut4` and `Census.Moments.lateEq` use
ordinary reduction, arithmetic tactics and finite-sum rewrites.
There is no native decision tactic, external certificate or
native-function call on this proof path in the inspected source.
The word `Native` in the filenames provides no evidence of native
evaluation. `#print axioms audit41` is present. The complete
transitive axiom set needs the VM output for that exact theorem.
The checklist's L.4.1 linkage is at the proof route level.
`audit41` imports the two older moment and lookup modules and takes
no proof premise for `dpFull_eq`.

## L.4.6 — incomplete bound

**SOUND by source inspection with the import repair.** The outer
module `Uniform2752LateProductFastDP` has the same blob at
`0f2ed543ee` and `b12e999b10`. The first revision's
`Uniform2752LateProductFastDPCore` calls `fastPeak` while importing
the earlier raw-peak module. The import repair selects
`Uniform2754LateProductCache`, which defines `fastPeak` and imports
the raw module. It also proves `fastPeak_eq` by comparing cached
and uncached entries for all the bounded inner indices. The audit
of the callable certificate uses the repaired import graph.

`fastDP_132_ok` proves the Boolean certificate with
`decide +kernel`. The checker enumerates `n = 7, …, 28`,
`u ∈ {16, 32, 64}` and `c ∈ {0, 1}`, for 132 tests.
`rootBound_of_checkAllTriples132` uses the index `n - 7` in the
outer list and dispatches all six width-channel pairs to
`checkTripleDP_sound`. That proof bounds the normalized root
charge by the checked price with its rounding allowance.
`weightedIncomplete_of_root` supplies the mapped day prices
for both channels and applies `incomplete_of_days`. Those steps
give the closed conclusion `pooled incomplete ≤ (384789314 : ℚ)`.
The final theorem, certificate and root adapter each have an axiom
print.

These verdicts are independent source audits. The numeric checks,
kernel builds, and axiom print outputs were not run here.
