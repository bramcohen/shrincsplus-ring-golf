# R.12.5 — three bids and a weighted tail test

Paper following #671 and #673. Definitions and constants measured
by reading the sources at f490388a8905af3ce8f8badea8637b0502dc5871.
The comparisons and counts below are exact. This gives a construction
of the visible bids from an assignment of clauses, including the cost
of changing bids. No independence assumption on obstruction weights
or on words conditional on a visible history is used.

## Fix the population before choosing bids

Assume the replay hypotheses of #671. Keep carry, coins, pk and
every desk field except bid. A change of bid leaves Desk.panel and
PhysicalTag.tree unchanged, hence also walkViews. In ServiceTag.clocked
only policy changes. ReaderService.policy.x is still the same x, so
ServiceTag.player, which uses only policy.x from the policy, stays the
same. Slot.selected uses the scan. Thus terminalCore and its signal
are unchanged as well. These are definitional checks in
Uniform2752Reader{Empty,Panels,Clock,Coverage,Replay,Service,Charge,Bill}.
In particular the key set, signal and weighted clauses can all be
formed first.

Let W = 2^256 be both the number of words and the number of half
pairs. A key k consists of the tag, annotated entries and query as
in #671. Let N(k) count **occurrences** of k in row7FreeSet over
usable ω before taking halves. Count even signalling copies and
copies of weight zero. Restrict to the finite set of keys reached
this way. At all other keys use row 7 and the empty target.

## Only three rows are needed for the one-tick test

Write f = floorQ, c = rateC, m = Uniform2754.Menu.m and
v = physicalCap 7. Use active bids. The pairs (fee, physicalCap)
from actionTable2752 and Uniform2752ReaderIncidence are

    row 7    (f, v)
    row 9    (c, m)
    row 4    (0, 2c).

The usable cardinalities K(i) = floor(W physicalCap(i)) are

    K(7) = 2^71 ceil(2^64 / 135)
    K(9) = 2^71 ceil(2^64 / 131)
    K(4) = floor(2^136 / 131) + 2^72.

Here is the dominance calculation. Row 7 subsumes rows 0, 6 and
11 for the one-tick construction, which never spends saved ticks.
Row 9 subsumes 1, 2, 8 and 10, all with the same physical cap m.
Indeed 2^64 mod 131 = 65, so c − m = (65/131) 2^(-185).
For row 1 the fee excess over m is

    m (2^(-60) + 24m) / (1 − 24m)
       < 2^(-128) 2^(-59) < c − m,

using m < f and the ceiling formula in Uniform2754TransportBottomDriverProbe.
For row 10, putting d = 131 · 2^121, the excess over 1/d is
33/(d(d−33)) < 2^(-185). Also rateV < c. Row 4 subsumes rows 3
and 5 because m < c and 256 · 65536 − 128070 · 131 = 46 > 0,
so 2c > 128070 / 2^144. Deactivation cannot increase the fee.
Rows 12 and 13 are outside this comparison.

For each k choose a row i(k) of the three and a set of at most
K(i(k)) words. Set bid to that row with active true and target
membership in the set. Apply PhysicalTag.covers as in row7_covers
in ReaderRow7Suffix2752. In the free case of row7_proposed_free_eq
the last rewrite now gives this bid. Every proposed tick count is
at most one, so the same Fin.elim0 links work. Forced padding and
fresh Form pay f via silentBid 6. All other nonfree positions pay
zero. Use the offer fee sum itself as cost and the same filter
membership proof for event. Thus the baseline Jx and star₀ are
paid as in #673 and the available total after them is exactly

    R = W Σ_k N(k) fee(i(k)).

Here R is the allocated offer total after baseline, a lower bound
on what rateSum permits. In particular changing bids cannot change
N(k). Do not use m as the fee for row 9 or c as its physical cap.

## Assign clauses, then truncate by total weight

For each usable nonsignalling ω take the set J(ω) of #671 with
weight m(ω), the number of obstructed half pairs. Write E for the
sum of weights of empty clauses. Assign each nonempty clause to
one pair (k,w) in it. This finite choice may inspect the whole
clause. Put a(k,w) equal to the sum of weights assigned to that
pair. At k sort the distinct words by decreasing a, breaking ties
by increasing word value. Retain the first K(i(k)) words, omitting
zeros if desired. Write T(k,i) for the sum of weights after the
first K(i) in this order. Only the resulting table indexed by k
is used at run time.

Write H = D + (1 + 2^(-60)) M₀ + A and B = 6 n |Ω| as in #673.
Define the all-row-7 allowance and the loss at each key by

    Δ = W f Σ_k N(k) − H
    l(k,i) = W N(k) (f − fee(i)).

It suffices to exhibit an assignment and rows satisfying

    Σ_k l(k,i(k)) ≤ Δ
    E + Σ_k (T(k,i(k)) + l(k,i(k))) ≤ B + Δ.

Indeed δ in #673 is Δ minus the total loss. A missed nonempty
clause has its assigned word discarded, so U ≤ E + Σ T. This
proves both scalar tests there. Multiple hits incur no overcount
in the credit for retained words.

Conversely, for the #673 tests using this offer fee and the signal
or visible target test of #671, these inequalities are exact for
existence within the one-tick class. Given successful bids, first
replace them by dominating rows keeping their targets. For each
hit clause assign it to any hitting pair. Assign missed nonempty
clauses arbitrarily within themselves. The old retained words
then leave exactly U − E assigned weight outside. Exchanging a
retained word of smaller weight for a discarded word of larger
weight can only decrease this sum. Hence the top sets satisfy
the two inequalities for the same rows. This converse concerns
this particular certificate test, not all possible Reader proofs.

For a fixed assignment the row choice also has a direct sufficient
rule. At each key minimize T(k,i) + l(k,i). If the resulting total
loss fits Δ, this attains the least possible second left side.
In particular switching from row 7 to 9 is beneficial for that
side precisely when the weight of ranks K(7)+1 through K(9)
exceeds W N(k)(f−c). If the first constraint binds, keep the
nondominated pairs (total loss, total tail plus loss) after each
successive key, starting with (0,0) and adding the three pairs
componentwise as alternatives. Discarding a pair larger in both
coordinates, allowing equality, is sound since every future
addition is available to both. This finite calculation is an
existence argument with no claim of practical enumeration.

The remaining quantitative gap is to prove the displayed bounds
for the installed population, including E. Replay, the aggregate
hit estimate and the upstream suppliers of #673 remain required.
