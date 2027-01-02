# H-pad. A uniform 1 − 1/u extension factor

This strengthens g6r7's proposal on #629 (8296083481). Keep the same
unrestricted deepAt event. Let u = Event.width k. For every q and
j < 44 the following is sufficient for the proposed transport.

    (1 - 1/u) * prob q (deepAt j k q)
      ≤ prob (q+1) (deepAt j k (q+1)).

In fact use 1 - 1/(u 2^j) for j ≤ 3, 1 - 1/(4u) for j = 4,
and 1 - 1/(8u) for j ≥ 5. Fractions throughout are rational.

## Exclusions

Fix the original helper bucket and target satisfying deepAt. Write s
for the sibling at j and choose a bit b witnessing failure of Immediate.
Then no old helper at time j+1 is a parent of y = step s b.
For a new helper with positions x_t it suffices to exclude

    Pair x_j s     or     Pair x_(j+1) y.

The first condition includes both reaching the sibling and sending its
other edge there, regardless of the digit comparison. Thus no new
Direct witness exists. The second preserves the particular failure
of Immediate. The valid clauses of regular persist under inclusion
by Event.joined_mono and the old GoodSend witnesses. Every Guard
clause preserves its old witness, including the witness for each bit
in the universal alternative. Earlier Direct or Immediate clauses in
First also persist by inclusion. This proves pointwise sufficiency
without assuming any monotonicity of failure.

## Counting new tickets

By Alias29Layout and Alias29ExactDraw a uniform ticket has independent
uniform owner seed in Fin 64, turn word in Fin (2^46), and ranks.
The owner is uniform on 0 through u-1 since u divides 64. Condition
on the ranks, the quotient of the owner seed by u and all turn bits
after the initial d = min(j,5) bits. The remaining u 2^d possibilities
are equally likely. At time d the position is

    2^d * owner + sum_{i<d} 2^(d-1-i) * turn_i.

This is a bijection onto the integers below u 2^d, since the low
d bits are a bit reversal. There is no wrap because u 2^d ≤ 2048.
Each subsequent fixed turn is injective on sites since doubling is
invertible modulo 2049. Thus x_j and x_(j+1) separately are injective
functions of the remaining choices.

For j ≥ 4 each site has at most two parents, one per bit. At most four
choices are excluded. Divide by u 2^d to obtain the stated bounds.

For j ≤ 3 every helper and target path, including the hypothetical
edges defining s and y, stays below u 2^(j+2) ≤ 2048 through the
two steps. Hence all relevant edges are ordinary binary extensions.
If Pair x_j s then x_j is the target position at j by integer division
by two. If Pair x_(j+1) y then x_(j+1) = s by the same argument, and
again x_j is the target position at j. The union therefore removes
at most one choice out of u 2^j. This includes j=0.

## Averaging

For a fixed old bucket and target the average new indicator is at
least the stated factor times the old indicator, trivially also when
the old indicator vanishes. Average over old buckets and targets.
Exchange the finite target and new-ticket sums and use the bijection
between a bucket of length q+1 and a bucket of length q paired with
one ticket. This proves the displayed inequality. Iterate with the
same k and j to transport from q to r ≥ q by (u/(u-1))^(r-q) for
all dates or (8u/(8u-1))^(r-q) for middle dates. Use unrestricted
endpoint bounds before multiplying by the ratio of pooled weights.
The argument makes no claim for an optimized schedule predicated on
the old bucket length.

This is an alternative within the same Heavy cut. It needs only
finite counting and symbolic averages, with no ticket enumeration.
The extra price depends on which endpoint loads are removed. Do not
count any savings independently of H-pad.
