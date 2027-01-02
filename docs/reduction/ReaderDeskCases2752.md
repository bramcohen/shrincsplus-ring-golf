# R.12.2–5 — receipt presence, padding and six bid choices

Provisional paper result pending the closure map. Definitions measured
by source inspection at a26965a5ae and the rate table on main at
5e1514e333. All comparisons below are exact rational inequalities.

## Eliminate two branches from the sign test

For the reachedTableBy construction fix a source s, rule and D. At q
define B(q,y) by existence of v,n,r with Reached D v n y, q equal
to issuedKey v n y, r.At s v n q y, Traced r and rule v n y r.
There is no row variable. For a message m let A(m,y) mean that the
installed opening at m returns some q with B(q,y). Use the installed
opening here even when the posterior desk lookup is none.

Then issue m is present iff some y satisfies A(m,y), and any actual
output y satisfies A(m,y). Indeed an output requires a row hit by
Signing.issue. Apply reachedHitBy and unpack backedBy. The witness
output equals y by Receipt.Matches.project applied with that very
hit and Option.some injectivity. Conversely a witness produces a
backed row via Receipt.At.entryMatches. Reached.guard supplies the
catalogGuard automatically. Hence reachedTableBy selects a row.
Apply reachedHitBy and Receipt.Matches.project to the selected row
to get a present output. The selected witness may differ from the
original one.

Thus at each posterior key of #573 compare existence of A across
occurrences. A mixed result refutes P. For all absent use none.
For all present it suffices that the union of witness outputs is
subsingleton. This latter test is also necessary under within-source
coherence of witness outputs at the issued key. No demand that the
same raw row was chosen is needed. The remaining comparison is of
actual reached trials across copies. No automatic cross-copy coherence
is implied by ReachedComparisonsBy.

## Padding has a common word

For Menu.four in ReaderInstalledOrdinary2752 substitute rawR,
rawUpper and actualUpper d.keep into Physical.recorded_low and
Physical.upper_low. Their possible low bytes are respectively
{0,4,231} and {0,4}. Neither contains 255. Thus gate_none_low
applies to padding without any condition on keep. As in low_bg,
the low byte excludes 1,2,231 so shape_disj excludes a deep decode
and Form. For the table use padQ_bg with the two exclusions. For
the rule unfold Menu.layer.other and gateOther at the failed gate
lookup, obtaining some (h padding) for every history. No release
or cache observation enters this result. The quarter shift affects
only byte 231 and the splice only byte 3. Consequently take Desk.back
to be extend D ∅ x at padding, x the spliced tag table. Outside D
the common default suffices. The same gate exclusions work at byte
3, where the splice prevents this last background comparison.

## Reduce arbitrary priced bids without changing tick consumption

Consider the lower bounds on rateSum and the positive implications
into marked, with arbitrary Priced Desk.quote, fixed responses and
paths as in #573. For each visible free key it suffices to try

    11, 7, u, 4, 12, 13

where u maximizes actionTable2752 fee on {1,2,8,9,10}. Use active
true. All five candidates for u have identical physicalCap m and
one tick. Replacing any by u preserves the target. Rows 0 and 6
can use 7 since their cap is zero and fee at most floorQ.
Rows 3 and 5 can use 4. Their fees are zero and

    2 m ≤ 2 rateC
    128070 / 2^144 ≤ 2 / (131 * 2^121) ≤ 2 rateC.

The first follows from ceil(2^64/131) ≤ 2^64/131 + 1 and the
second from 128070 * 131 = 16777170 ≤ 16777216. All replacements
have the same k. Activating can only increase fee by ActionRate.Valid.
Keep every target unchanged, so FitsRow holds even off the paths.
Forced choices including Form are unaffected.

For a fixed assignment run the balance recurrence once per path.
By Bid.ticks and act, each affordability decision and next balance
is identical under the replacements, including a failed decision
returning blank 0. In particular any PrefixBudget survives. By
Desk.same_panel the terminal signal is unchanged. At affordable
free occurrences Bid.guard gives the identical target and the fee
weakly increases. At all other positions the choice is unchanged.
This proves both directions of feasibility for this smaller family.

Discard assignments failing the required fee sums. For each required
mark without signal, take the set of (visible key, tape answer) pairs
at affordable free suffix occurrences. Choose one pair per set and
require at each key at most floor(2^256 * physicalCap row) **distinct**
chosen answers. This is exact by suffixHit and FitsRow in one direction
and membership bids with Bid.guard in the other. Repeated occurrences
of the same answer consume only one place. Use empty targets off the
chosen sets. If PrefixBudget is required separately, also discard
assignments violating it. This gives a finite test on the occurring
keys. It does not certify that the installed instance passes it.

Open obligations include agreement of A across occurrences, W conflicts
outside padding, alignment of walks and the actual fee and mark tests.
No conclusion for a consumer requiring a particular Action constructor
or exact fee equality.
