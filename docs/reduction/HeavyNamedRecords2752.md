# Prefix exclusions and named tape assignments

To instantiate [HeavyJointHeads](HeavyJointHeads2752.md), retain in the
state the prefix of names, survivor lists, last prescriptions and any
run bits still owed. The Records.prev component need only expose
the last prescription when it is an eligible marker. At an invalid
prefix let every transition cost be zero. This avoids imposing any
cardinality or disjointness statement about a prefix failing the
physical tests.

At a valid prefix let D be the forbidden label set, with size at
least the stated deduction k. For a permitted label the transition
is bounded by labelBudget + exit + prev.elim 0 extra. For a fresh
label use fresh_le_budget. For a released label use Leg.bound,
charging its delta either to exit or to the last eligible marker.
For a forbidden label the transition vanishes. Sum the masked
labelBudget and exits using [HeavySinks](HeavySinks2752.md).
Specifically the masked basic sum plus k/2048 is bounded by
q labelBudget + exitCap, so the Records.base field may be any
nonnegative value at least that last expression minus k/2048.
The increment for incoming edges remains outside Records.base.

For fixed selected markers do not collapse tape outcomes carrying
different name assignments. A term i has a name sequence f and a tape
vector a, with a_l in W(f,l). Require joint injectivity on these
terms (or group terms with the same pair and bound their total).
For each f, sum over the product of the W sets by finite distributivity.
A witness per label bounds its mass by labelPrice times a nonnegative
scalar u(f,l). The product of scalars is bounded by a common u.
This permits the actual number of bits paid on a label to vary with
the names of survivors. The count of bits over all labels is fixed.
For bad assignments take a zero scalar on one empty factor, or
restrict to the image of the term set before invoking witnesses.
Summing pathPrice over all f now gives Records.total times u.
This is the cover needed in HeavyContactColumn, without a uniqueness
assumption on orders or labels at fixed tapes.
