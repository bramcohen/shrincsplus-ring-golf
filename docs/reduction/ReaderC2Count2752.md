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

## Initial sign at arbitrary length

The first padding example extends to the whole initial block. For a
compiled sign root put r = min(q − 4, 3115008), with natural subtraction.
The exact contribution from these ticks is r copies of castQ floorQ.
Constants measured from ReaderService.pad, PhysicalTag.tree, row 6 in
actionTable2752 and Windows93.floorQ at ddaf406348 give floorQ = 1/2^128.
No estimate of later fees is used.

The tree is reads padding t 3115008 for the padded sign continuation t.
At step i ≤ 3115008 its residual tree is reads padding t (3115008 − i).
Induct on i. The ask continuation ignores the word, so Service.next strips
one read whether it finds a cached value or obtains a new one. For i < r
the encoded session observes an ask at padding. The frame test fails and
the padding branch precedes the cache and classifier. Each such offer
uses row 6. Restrict the nonnegative suffix sum to these indices. This
lower bound holds for any fixed desk on this signing branch, including
the default desk. It gives no credit for a halted root and does not assert
that a particular installed population contains a signing branch.

## Presence from the two exact counts

At bundle E 7c16240792 the installed usable-tag premise follows
without a new fresh-tag hypothesis. Use the equality observation_count,
not its one-sided consequence observation_count_le. The following
identities are exact, measured from ReaderSourceObservation2752,
ReaderConcretePopulation2752 and Uniform2752ReaderTags.

Write X = Ω × Fin (2^128) × Fin (2^128) with Ω = S.P.space (Q−6).
The measured replication factor is W = 2^128 · 2^128, so |X| = W |Ω|.
For each b use b itself as fallback and sum the counts for tag b over
all observations y. The law atomLaw is a ProbComp with total mass one.
The joint fibres partition the b-fibre. All summands are nonnegative,
so castQ commutes with this sum and reflects equality. Consequently

    |{i : tag i = some b}| / |X| = T.w b.

If X is empty there is no point to check. Otherwise summing over b
counts each present point exactly once. By tag_total this gives
|present| = (1 − lostMass) |X|. Independently S.count gives
|unusable in X| = W · lostMass · |Ω|. Hence |usable| = |present|.
By S.idle_of_unusable the present set is a subset of the usable set.
Equality of finite cardinalities gives equality of these sets. This
also works with an empty tag type since no global fallback was chosen.
It discharges tag presence for fixed_iff. Price and mark feasibility
remain distinct obligations.
