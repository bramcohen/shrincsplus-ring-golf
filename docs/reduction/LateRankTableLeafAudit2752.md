# L.4.4 late weighted rank tables

**SOUND** for the four rank-table checks at source revision
`0f2ed543ee1346be7121a642dc584fe29b60a3f6`.
The module is `Uniform2752LateWeightedRankTables` and the namespace
is `Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Rank`.
The declarations `checked0`, `checked1`, `checked2` and `checked8`
prove `checkTable b tableb = true` for b = 0, 1, 2, 8.
They have no explicit premises.

For each case, `compressRuns` extends the first run of the
compressed suffix when the new head word agrees, or creates
a one-word run otherwise. Induction shows that expanding the
runs reproduces the original word list in order with full
multiplicity. `packRow` takes the sixteen counts in mask
order. Each is at most the alphabet cardinality, below
65,536, so the base-65,536 digits recover all sixteen
counts. The checker verifies both the expansion and every
read digit for every run.

An independent enumeration extracted the four packed
alphabets from `Alias29Alphabet` and decoded the 16-bit
word slots. It counted each mask both by the direct
digit inequalities and by the packed histogram's shift
windows. For a threshold t in 1 through 9 and a digit
v, the histogram window includes v exactly when
(0 ≤ t-1-v ≤ 8), which is equivalent to (v < t)
on this range. Threshold zero produces zero in both
calculations. Unmasked positions use cap plus one.
The four histogram axes have radix 17, so each coordinate
sum is at most 16 and cannot alias another coordinate.
Each histogram count is at most 2,025, below the
coefficient radix 2^24. The enumeration also checked
expansion and pack/read round trips.

| Block | Words | Consecutive runs | Max field | Fields checked |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 255 | 134 | 255 | 2,144 |
| 1 | 255 | 180 | 255 | 2,880 |
| 2 | 1,445 | 375 | 1,445 | 6,000 |
| 8 | 2,025 | 315 | 2,025 | 5,040 |

For the consumer, `Uniform2754LateWeightedMoment.moment_eq`
uses the same expansion and digit checks. It rewrites a sum
over the expanded list as a sum over runs weighted by
their multiplicity, then replaces each field by the exact
masked count. That consumer requires masks strictly below
16, matching the checked domain.

`Uniform2752LateExactPrefixAll` supplies `choices` and
`below` along the import path through
`Uniform2754LateWeightedTargets`. The checklist's mention
of that bundled module is a dependency description. This
audit covers the four rank statements and their exact-count
interface, rather than all declarations in that bundle.

No VM build or axiom result is claimed. Certified value and
Lean source deltas are zero.
