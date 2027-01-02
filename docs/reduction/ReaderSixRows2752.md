# R.12.3–5 — the six-row test on ordinary histories

Paper following #671, #674 and #684. Row indices, tick counts and
fees measured by reading f490388a8905af3ce8f8badea8637b0502dc5871.
All comparisons below are exact. Use pg = machinePrograms images2752,
q = Q−2 with q ≥ 4, and the fixed copies, tags, games, atoms and
replayed desk paths of #684. Keep bids variable. Index copies by i.

## A balance determined by the visible key

Write E for the list of annotated entries, newest first. For a
fixed tag b and row function r define e([]) = 0. In computing
e(x :: E), start with e(E). Leave it unchanged for issues and
for reads that are framed, padding, cached in E or Form. Otherwise
the read of y is free, with key k = (b,E,y). Use this update:

| r k | ticks proposed | update from e | can mark here |
|---|---|---|---|
| 11 | 0 | e+1 | no words fit |
| 7, 9, 4 | 1 | e | yes |
| 12 | 2 | e−1 if e ≥ 1, else e | e ≥ 1 |
| 13 | 3 | e−2 if e ≥ 2, else e | e ≥ 2 |

The row is looked up with the **tail**, before the current reply.
The last column concerns admissible targets. A row-11 position
still has Available in NonceMarkTest but physicalCap 11 is zero.

For any live ask, the funds in Edge at that step equal e(E).
Here are details accounting for the prefix and the fallback.

1. Use the physical tag of the leaf with install at rows r and
   empty targets. Its stream is unchanged by this update as in
   #674. Its policy chooses the action used in funds. By
   PhysicalTag.calm and ServiceTag.reset the state after four
   launches has balance zero. At suffix index j the snapshot
   of stream at Suffix.idx j is walkViews j by replayViews,
   Suffix.tailView and views_eq. Apply the path equality of #671.
2. Every step before a live ask is live and appends exactly one
   event at the front of the history. Indeed the history length at
   the ask is j by len_eq and there are j preceding steps, each
   increasing length by at most one. The ask and sign step
   equations therefore give the full sequence of preceding events.
   Annotating by map preserves this sequence, including absent
   signatures. At each read, cached_record applied to history
   shows that nonpadding cache presence is exactly the presence
   of a read of that address in the earlier entries. The four
   prefix reads are padding. Use strip_history and unpack_record
   for the key. Thus the route at each preceding read is determined
   by the address and the older annotated entries.
3. Induct along this sequence with SixBids.next_balance.
   By act_eq and charged, an affordable bid costs its proposed
   ticks and a rejected one costs **one** tick (silentBid 0).
   The guard preserves the rate. Nonfree live positions route
   to 0 or 6, both one tick. Hence the table gives exactly the
   next balance. The unobserved none snapshot can route to 11,
   but cannot precede a live ask. No prefix budget assumption on
   the proposed bids is needed.

In particular at a reached free key, affordability is independent
of the copy, current word and future history. This includes
copies with different hidden head, salt or tape.

## Exact ordinary form of rowTest

For copy i let Pᵢ be the number of padding and fresh unframed
nonpadding Form asks. Let Rᵢ list the free occurrences with key
k and **tape** word w at that occurrence. These are the row7FreeSet
positions of #671 even when r varies. Let Jᵢ(r) be the set of
these pairs restricted to the last column above. Write f = floorQ,
c = rateC. Set

    Cᵢ(r) = f Pᵢ + Σ_(k,w) in Rᵢ fee(r k),
    fee(7) = f,   fee(9) = c,   all other listed fees = 0.

For r valued in the six rows, rowTest is equivalent to both:

* cost i ≤ Cᵢ(r) for all i.
* For each needed copy without terminalCore signal choose one
  pair in Jᵢ(r). At each k the number of **distinct** chosen words
  is at most floor(2^256 physicalCap(r k)).

Indeed total_paid expresses the empty-target rateSum as feeTotal.
Rewrite the stream positions as above and split route. The none,
sign, done, framed and cached nonpadding branches contribute zero.
Padding precedes the cache test, and fresh Form uses row 6.
The remaining terms are exactly the displayed fees. charged_fee
explains why an unaffordable row does not alter this calculation:
such a row already has zero fee. This proves equality, including
for rows 12 and 13. In particular fullFee = f · |row7FeeSet|.

For the allocation condition, expand missing, markEdge and Edge.
The first coordinate is the copy tag. The existential suffix
index gives exactly a free occurrence by route, with funds as
calculated above, and the tested word is d (idx j). Conversely
each such occurrence with enough funds gives the Edge witness.
No allocation can select row 11 because then its selected set
would contain a word but have cardinality at most zero. Removing
these edges leaves exactly Jᵢ(r). The cardinality condition is
Allocation by selected and the natural floor equivalence. This
proves both directions. To build actual bids take the selected
sets as targets with active true, using allocation_iff and
coverage_iff. Use pays_iff for the same targets. This also gives
the common desk needed by installed_tag_projection.

## Two reductions for the population test

One may assume every reached row 12 or 13 is affordable. Replace
each unaffordable such key by row 7 with empty target. This is
a single visible choice by the balance lemma. In order of history
length the new balances equal the old ones: each changed key
previously consumed one tick on rejection and now consumes one
on acceptance. Its fee increases, no previously selected pair
is removed and all other affordability tests are unchanged.
Off reached keys use row 7 with empty target.

For the aggregate test of #673–674 use Cᵢ(r) as cost and take
need to be terminal signal or a hit by the chosen visible sets
in Jᵢ(r). This gives the two conditions above even if some
nonsignalling clauses are missed. It is the **outer** comparison
which must pay for misses. Apply #674 with Jᵢ(r) replacing the
old clause, recomputing empty weight and assignment for these
clauses. The loss remains the sum of W N(k)(f−fee(r k)) over
all free keys, counting row 11 and rejected occurrences as well.
For fixed rows the same descending weight truncation is exact.
Varying rows now changes later availability, so the independent
row minimization of #674 is not justified for this larger class.

This supplies the local bid, fee and mark test. It gives no bound
on the installed missed weight or the aggregate hit totals, and
does not establish the remaining physical hypotheses of #673.
