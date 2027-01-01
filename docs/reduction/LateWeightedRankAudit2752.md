# L.4.4 packed weighted rank table audit

**Verdict SOUND for the table-check interface at `0f2ed543ee`.**
I inspected `checked0`, `checked1`, `checked2` and `checked8`
in `Uniform2752LateWeightedRankTables` and traced how the
checked tables feed the rank-moment comparison. I did not
re-evaluate the four kernel checks.

Each table compresses consecutive equal entries of `choices b`.
It keeps the original word id with its run length and packs
the sixteen `fastBelow b z m` values at bit offsets `16*m`.
`checkTable b` checks two independent equalities. First,
expanding all runs gives the exact `choices b` list, preserving
multiplicity and order. Second, reading each field modulo
65536 gives the specified fast count at that mask. Even if
packing accidentally crossed a lane boundary, the check would
still require the read field itself to equal the expected
count. The four declarations certify the check separately
at b = 0, 1, 2, 8.

`fastBelow_eq` in the histogram supplier compares the four
count thresholds to the exact definition from
`Uniform2752LateExactPrefixAll`. The masked digits use their
strict rank thresholds and the other digits use the cap
plus one, which accepts every bounded digit. This matches
the predicate of `RankMask.below`. `moment_eq` uses the
checked expanded list for multiplicities and the checked
fields plus the histogram equality for every mask in its
input list. Its mask bound is `m < 16`. Zero-copy entries
contribute zero and require no membership argument.

The consumer's checked moment lookup and price lookup have
their own checks. The concrete date certificates supply
these alongside the rank tables. The rank-table result is
therefore the intended check for the underlying list and
masked counts. It does not certify a separate price cache
without that cache's own check.

The four checked roots print axioms in the source. No VM
or axiom result was obtained in this audit.
