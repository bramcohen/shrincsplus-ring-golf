# Interval bound inside startMean

Fix one record as in JointTermSize, including the target core R (owner
and 44 turns), initial labels I, accepted tag, guard offsets, named
token lifetimes and the eleven actual masks. Put u=Event.width k.
Let g be the original-draw indicator of this record times a constant
nonnegative coefficient a. Include any reciprocal extra order factors
in a. The target and helper rank vectors remain variable. Write pᵢ
for the probability of the recorded mask given exactly the active run
intervals and divergence turns in block i, over rank vectors only.

With the contact separation of BandCover and JointPrefix and the
terminal separation of forestAway, the claim is

    startMean k I g ≤ a / (u·2^44) · (∏ i, pᵢ) · 2^(−b) · ∏ y, Tᵧ.

Here b counts every prescribed run bit, one entry bit per extra, and
one bit for the all-false endpoint if present, whether that label
arrives or exits. The Tᵧ are the fresh or released endpoint factors
of InteriorHistory §2, once per request, including the ordered guards.
The all-false bit belongs to the first mixture, so remove it from b
when performing the 128-word average. Likewise use the run factors
only once when passing from pᵢ to the polynomials in JointWordLaw.

## Realizing the interval interface

Scan dates 0 through 44. Start one token for each initial center.
At turn t close tokens in leave t, retain all others, and open
the arrivals at t+1. By enter, the names after the step are exactly
centersAt (t+1), without duplicates, which proves the invariant by
induction. An old token continues precisely when the helper bit equals
the target bit, since the two children differ by one modulo 2049.
A new token has the opposite bit and the prescribed arrival site by
ArrivesAt. In a four-turn block fresh separates every new name from
the entering set and all earlier arrivals. Thus one can take T i in
TapePrice.intervals to consist of exactly these tokens, including
arrivals on the final turn. The label map is constant in Outside,
injective by fresh. Evaluate Resolves at the recorded active tokens,
using the recorded divergence and vector digits. Take test i to be
the indicator that this gives exactly the recorded mask. On every
draw in the record these tests equal one, so vectors holds with
rest the positive prescriptions below. Discarding the no-additional-
center test here is sound even if a relaxed draw has other centers.

For each label in chronological order keep a cursor v and its known
site X, initially date zero with the helper's owner. For an initial
token immediately process its run. For any request at s append
[v,s) testing endpoint X (s−v) word = its site. Then move to s with
that site. A root without a prescribed bit leaves this cursor there.
For an arrival or a separate exit append [s,s+1) testing its bit.
On an arrival process its run from s+1. To process a run from r
ending in divergence at d append [r,d+1) testing agreement through
d−1 and disagreement at d. On survival append [r,44) testing
agreement. Advance to the right endpoint with the resulting site.
An empty interval tests the empty word. A guard or a 45-contact
ends the list. All request sites are fixed by the target core, role
and coordinates. In particular t=43 uses outer at t and the side
read from turn 43.

The cursor never passes a later request on the same label. Indeed
an intervening center cannot witness an alternate site, the exit
site itself is excluded by separation, and a terminal selected label
cannot witness a 45-contact. An unselected label **can** use turn 44.
A separate exit also occupies only its one bit. The move preserves
per-label order by prescriptions. Hence the intervals are pairwise
ordered on each label, stop at 45 or earlier, and satisfy Intervals.sep
and stop. No partition of unused bits is needed.

Use the endpoint and prescribed-word indicators as w. Let C be a
times the indicators for target core R and exact initial owner set I.
In the forced calculation there is no remaining column test in C.
The target tag and selected columns are already substituted, and all
negative tests have been erased. Thus visible does not affect C or
the owner arguments to w. By position, every true record implies
OriginalCover. In particular tape_last reads the actual original
column bit when a date-45 interval requires it, without a second
factor one half. The record was transported by forcedPlain before
this operation.

## Averaging

Intervals.factors, avg_endpoint and avg_prescribed give the claimed
endpoint counts and bit factors at fixed owners. Only the first
endpoint of a noninitial helper can read its owner. For TapePrice's
h take the indicator of equality to R.owner on I, and outside I the
indicator of inequality times that first endpoint factor (one for
an unused label). Put the remaining factors and the target-core
indicator in K. The average of K contributes 1/(u·2^44) for R.
The owner product is

    (u−1)^(q−|I|) / u^q · ∏ fresh y, Tᵧ,

since every noninitial owner averages on precisely u−1 options after
removing the equality. Multiplying by u^q·2^200 in normalized and
using startsExact cancels (u−1)^(q−|I|)·2^200, positive since u≥16.
The vector product is exactly ∏ pᵢ by vector_law. This proves the
displayed claim. The fixed tag average and guard factorial are external
in pinnedExact. They must not enter this record price.

The remaining uniform estimates concern converting the transition
charges to the actual staged prices and constructing the full ledger.
This is a paper argument, conditional on the stated separations.
