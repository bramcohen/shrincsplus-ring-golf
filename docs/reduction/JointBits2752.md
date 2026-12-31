# Discard offset patterns that cannot supply distinct guard bits

For target directions u,v and offset letter d, let maySupply d u v i
require some pair of helper directions for which the site equality of
a supply at bit i holds, ignoring all rank constraints. Use a helper
starting at distance6 d and a target at zero. With a,b denoting the
two ends, bit 0 allows a.leaf or a.sib equal to b.sib, bit 1 allows
either equal to b.leaf, and each other bit allows a.mid or a.opp
equal to b.opp or Pair a.mid (step b.opp (decide (i=3))).
Define Feasible o as existence of common target directions and an
injection assigning each position of o an allowed bit.

```lean
theorem countFeasible (n : ℕ) (o : Offsets) (pos : 0 < orderedCount n o.2) :
    Feasible o
```

A positive sum supplies an actual target, center tuple and guard tuple
with score one. For an arbitrary score-one list of masks below sixteen,
prove by induction on its length that each entry can be assigned a
distinct set bit outside the starting mask. At a cons, strict growth
supplies one new bit by the four-bit truth table. Recurse with the
updated mask. Every bit provided by the induction is outside both
the starting mask and the head mask, so there is no collision.
Translate the resulting test bits by testBit_mask. Dropping rank
requirements leaves exactly the stated geometry. Initial orTuple is
below sixteen by orTuple_lt. This only uses necessary conditions.

For a fixed source, a nonzero mass in a cell implies positive orderedCount
by orderPositive, so a nonfeasible word gives the zero draw. Nonnegative
row products and guard prices discharge its scalar inequality. Hence
OrbitQuote only needs tests at feasible representatives. Permutations
preserve feasibility by relabeling the positions. Enumerating the weakly
sorted words by length gives 1, 6, 19, 40, 55 feasible patterns out of
1, 6, 21, 56, 126 respectively (121 of 210). This count is a separate
finite calculation, not an assumption of the reduction.
