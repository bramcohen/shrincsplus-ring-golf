# Mark capacity at the actual balance (R.12.3–5)

Fix the bid row at every visible key, independently of the target.
A key is an annotated history and a query. Across copies include
the tag as an additional coordinate. Use the actual enlarged snapshot
stream. Define route s in Fin 14 ⊕ Key as follows. None forces 11.
A done or sign forces 0. At an ask the tests in order are frame
(forces 0), padding (6), cached (0), Form (6), then the free key
((Panel.strip es).map unpackEntry,q). This is exactly proposed
padding (seedBid p.quote) for the desk with its bid field replaced
by an active bid of the chosen row and target, using silentBid in
the forced cases. In particular this works on arbitrary snapshots,
including histories that do not encode any ordinary history.

Define offer to be that bid. For balance e define accepted to be
offer if offer.rate.k ≤ e+1 and silentBid 0 otherwise. By
act_proposed, SixBids.rejected and guard_silent, actual act equals
guarded accepted. Its rate equals accepted.rate. For targets satisfying
FitsRow at every key, the actual mark at w holds iff route is a
free key k, row(k) costs at most e+1 ticks and target(k,w).
Every forced or rejected case has empty target. The guard retains
each affordable free target by Bid.guard.

Compute balances once with the everywhere false target. At a fixed
balance the rate on an arbitrary other target is identical by cases
on route, since the row and activation determine both rate and
affordability. Induction from zero using SixBids.next_balance now
gives equal balances for all indices up to the stream length. Thus
all fees are target independent, and the mark test uses exactly the
balance computed with empty targets. In particular neither an
unaffordable mark nor a missing snapshot contributes an edge.

For any type I of copies that require a mark without signal, define
E i k w by existence of a suffix index whose test has affordable
free key k and tape answer w. The following criterion also works
for an arbitrary relation E. There are target predicates obeying
FitsRow at every key and covering each i via some E i k w with
target k w iff there is one choice (k,w) per i along E for which
at each k the number of distinct chosen w is at most

    2^256 * physicalCap (row k).

Indeed choose one covered edge per i. The predicate that an answer
was selected at k is contained in target k, so use FitsRow.subset.
Conversely use exactly those predicates as targets, empty on unused
keys. The filter is on the finite answer space, so duplicates consume
one place even for an infinite copy type. No inhabitedness assumption
on I or the keys is required.

For a fixed leaf family, replace only the bid field and evaluate the
streams at cleanCore. They are independent of this replacement by
the same projection argument as NonceSixBill2752. Restrict I to
copies with the required hit and no terminal signal and include
their tag in E. The criterion then gives exact feasibility for marks
on these fixed rows. Fee lower bounds may be checked once on the
empty targets. This theorem does not assert such choices exist for
an arbitrary family.
