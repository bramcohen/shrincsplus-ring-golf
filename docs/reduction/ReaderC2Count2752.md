# C2 on installed walks

Source 1fbd8afc18. Exact figures from ReaderIncidence, ReaderProposal
and the action table. This sharpens PR 587 and corrects a qualification
in PR 584. The first padding example must use a compiled tree beginning
with sign. The pad definition wraps sign, leaves done alone and passes
through asks. The claim that every tree starts with padding is false
(take done). The positive-fee witness uses the sign branch only.

## An installed count without upper shape assumptions

Let A₀ be the indices on the installed walk with an unframed ask that
is padding or a cache miss. For all i with r6Kind i nonempty, i ∈ A₀.

* First supplies a Form cache miss, hence unframed by PlayerPathPolicy.
  Star requests padding and the cache is irrelevant.
* HitMid and the decoded quarter branch of HitDQ give cache misses and
  ring queries by decode. Their low byte is 231. For DeepEvent use
  deepAt_some and deep_low, also 231. This includes the other HitDQ arm.
* HitUp supplies the miss and membership in U.cells. Unfold
  WalkGates.installedGridData.U through the gate at (0,0) and
  ReaderInstalledOrdinary.upper to Physical.upperData (actualUpper …).
  Use Physical.upper_low for low byte 0 or 4. UpShape alone would be
  insufficient as Shape admits low byte 3.

In each low-byte case a successful frame would imply 3 by frame_eq.
Use installedGridData_Δ to identify services. Thus installed_budget
and the single-row fee bounds give B ≤ floorQ * card A₀. For the
posterior copy A from PR 587, card A₀ ≤ card A suffices. In
particular a common prefix of ask queries and cache-presence bits
through the last charged tick suffices: map each charged position to
itself. No continuation equality after that tick is needed. Formally
induct on the raw tree while a later charge remains, carrying the same
continuation, the same cache keys and equality of replies on earlier
asks and signatures. These last equalities are P/W obligations.

## Joint target reduction

Fix the reply part of every desk first. Desk.panel uses no bid field,
so changing only targets cannot change walkViews. Put one variable
L(b,es,q) per actual Desk.quote key after unpackEntry and stripping,
shared across all halves, slot witnesses and fallback parameters. For
each required copy with no terminal signal form the finite set of
pairs (key,word) at free walk positions, using the word of the suffix
tape at Suffix.idx. Collapse identical sets and delete strict supersets.
To preserve every clause it suffices and is necessary to hit each
remaining minimal set. For each key first commit all answers forced
by singleton clauses. Delete hit clauses, subtract distinct committed
answers from the capacity, and reject if this exceeds capacity or an
empty clause occurs. On the residual family an exact finite recursion
picks any clause and branches once per vertex of positive remaining
capacity, deleting all clauses hit by that vertex. Every satisfying
assignment follows at least one branch and each step removes a clause.
The row-7 capacity is 2^71 * ceil(2^64/135) by physicalCap. Count
distinct words per key, not copies.

Given success, set every free bid to row 7 with activity true and
those targets. In PhysicalTag.covers take c = seedBid desk.quote.
All usesAt are at most one by proposed, so link has empty domains.
Use the count argument for cost and the chosen vertex for event.
The terminal alternative uses the uncleaned core. This gives the
actual suffix inequalities via views_eq and covers.

An arbitrary event cannot be supplied: on a nonsignalling padding-only
copy the free clause is empty. For a useful sufficient choice take η
to be the event that a tag is present and that every corresponding fallback game signals
at the terminal core. Then empty targets suffice, but h_machine must
still transport Installed.alarm from historyCore to all those games.
No such transport or successful clause assignment for the actual
required events follows from the fee calculation. The cross-copy
count and mark obligations remain conditional on replay and release.
