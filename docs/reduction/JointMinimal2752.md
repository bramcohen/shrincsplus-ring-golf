# Exact geometric filter for a minimal terminal helper set

For n terminal centers and offsets o, define Viable n o by existence of
a target column t, a list of n center columns and an ordered column tuple
indexed by positions of o. At positions realize columns at distance6 of
the corresponding letter. Realize target and center columns at zero.
Require all four supplies jointly and, for each offset position, a bit
supplied by it alone (including no supply by any center).

```lean
theorem viableMass (S : Source k q) {x : Desc k q} {a : Bucket q} {r : Ticket}
    (nz : S.family.mass x a r ≠ 0) :
    Viable (finalState (trace c x)).2.2.1.val (pairOf (offsets k) x a r).2

theorem viable_iff (hg : ∀ f, 0 ≤ g f) :
    MinimalTests S c u g w ↔ ScalarQuote S c u g w
```

Take C = list of centers and G = guardMin. By paidOrder the injection
in guardPerm enumerates G. By guardMin_card and union_eq_15 every
bit is supplied. If a selected helper had no private bit, removing it
would retain full supply. The erased set is still disjoint from C and
is strictly smaller, contradicting guardMin_spec. Distinct positions
of guardPerm have different labels. Translate the supply statements
by suppliesAdd to the actual ticket columns, using supportedOffset
for selected helpers and equality of end positions for centers. Their
number is the final count by the measured descriptor.

MinimalTests restricts OrbitQuote to viable representatives. An
infeasible representative has identically zero pairDraw since every
nonzero summand witnesses Viable. Conversely the restricted tests are
immediate. This does not require center labels to be minimal.

An independent enumeration uses only keys with positive weight. For
each target it computes the mask sets at each of the six distances
and at zero. Iterate OR with the center mask set n times from {0}.
For each word try every possible tuple of nonzero masks and every
attainable center union. Require union 15 and failure of union 15 on
deleting each position. Permuting the word does not affect this test.
Across the 24 distinct target profiles the center iteration stabilizes
by step two. Of the 210 patterns the counts by length are (0,0,1,22,24)
at n=0 and (1,6,18,16,0) for n≥1, hence only 47 or 41 tests.
These enumeration results are estimates outside the proof kernel.
See scripts/JointMinimal2752.py for reproducibility.
