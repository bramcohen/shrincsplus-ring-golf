# R.12 — one draw for the shared catalog and the visible desk

Paper integration argument at f490388a8905af3ce8f8badea8637b0502dc5871.
Names and indices measured from the modules indicated (Nonce omits
Uniform2752). Logical equalities are exact. This gives a replacement
for the winner-specific part of policyDraw and matched_tag_projection.
The base kernel, tag counts and Room are separate inputs.

## Order of construction

Use the seed-refined tag b of #667 with canonical target X of #680,
ordinary MemberTab and the joint start of #679. Write e for
freshAtMember and use matchedCopies with all member and suffix
pairs. Give the pinned data the posterior game and decoded salt at
e t. For example, set the game on the row before pinData, which
sets the seed and salt by movedLabel. Equivalently use posteriorData
with decoded salt A and H whose first field is starts A: the
posteriorSalt calculation (division with remainder) reduces
writeStart back to A. Equality of the full salt is relevant to the
physical trial even though ObservedRow uses only its starts.

Let d denote this pinned data and f the fixed owner replies as in
NoncePinnedRoom. Fix a policy on raw tables. Define

    F₀ = offerInputs input f
    d₀ = withPolicy d policy
    O  = orderedData d₀ F₀.

Build the tag catalog C_b of #677 using issuedSource O. Take B_b
from acceptedAt on the failure fields at X. Define

    d₁ = {d₀ with catalog := fun t => C_(label (e t)),
                   accepted := fun t => B_(label (e t))}
    W  = orderedData d₁ F₀
    rs = directRows W hb.

No recursive definition: issuedSource W = issuedSource O
pointwise, since the two signing fields drop out. orderedTable,
orderedCache and quarterExam do not inspect these fields. In
particular neither the release nor the starts have changed since
forming O. Do not apply paidOrderedData after this step. It
replaces the catalog by reachedTableBy, losing the shared choice.

## Room and AtDraw

Assume the first Room of pinnedRoom for d and F₀, with the usual
representation, nonempty replica parameter, sites, inside and
messages premises of policyDraw. Use roomWithPolicy as in policyDraw
to get Room on O. For W and O the directPlan masks and fixed tables
are equal by funext on q and reduction, exactly the calculation in
winnerMask and winnerFixedTable. Apply room_iff_of_columns. This
also transports ColumnLaw directly by keeping sample and law and
rewriting live_eq. No identification of the two signing paths or
separate cache-stability assertion is involved.

On rs obtain back and u by room_iff_readout. Repeat the instance
lines of winnerRoom (tickets_pos, hasSpare, Nonempty Replicas)
and use physicalOfReadout. For DirectAgreement apply offerAgreement
with base d₁. Repeat policyUpper with W: use fromColumns and
beforeSource with the raw policy on PoolReadout.raw. At each
usable input directRaw gives the raw equality and applying policy
to it gives equality of the releases. This proves UpperRows and
hence CacheLocal by cacheOfSupplier with the directCache from
this agreement.

Use the proof of winnerAtDrawOfLocal from NonceWinnerDraw, with
the following two inputs in place of winnerEvidence.

* IssuedEvidence on rs is the proof of #677–683: construct Reached
  on this draw, use the two local place tests of #678 in the
  opening proof, and the common catalog equation for pack.
* Supply the installed implication of orderedInactive for base
  d₁ directly. In paidInactiveSuccessOfObservation change the
  argument of offered_to_eligiblePaid to W, a permissible arbitrary
  DirectData. Thus an offered trial gives x,v,u', the key, hash
  and place identities, ReturnedOffer and EligiblePaid. Take
  LocalSeek and High from the joint start at offerCarry, rewrite
  by offerCarry_eq and use x as witness of F₀.higher. Apply
  deterministic_normalized_observation to the return and these
  witnesses, then rewrite the key and hash. This is exactly the
  requested observed success. No catalog membership is used.

Now cacheGrid takes the issued evidence, messages, directScan,
destination, secret, u.destinationAt, u.secretAt, u.commonCoins
and locality. Use orderedInactive and orderedRanks at d₁,F₀
and conclude by atReadout. The same inactive implication and
orderedPhysicalExtract with ranksOfPhysical give the rank evidence
as in winnerRankEvidence. This argument does not require a
member-local backedBy proof for every catalog entry.

## Projection and paths

Keep b as desk index, including the canonical target X. For
NonceCleanTag.TagRecord use the following **projection** of b:

    raw = r,   spliced = V_r.symm X,   coins = b's coins,
    selector = b's fibre selector.

In particular do not use X itself as the spliced field consumed
by TagRecord.pair and key. Indeed at a represented row y with
ordinary table H₀ and dummy m,

    V_r.symm X = spliceMsg (phiShift S H₀) m

by #680. Thus clean_spliced_shift gives exactly cleanTab H₀.
For MemberAlignment repeat matched_alignment pointwise on the
member and suffix pair. Use liftedPerm2752_raw and liftedPerm2752_coin
for the other fields. Only the label identity at y = e t is used,
so no projection formula on an ineligible row is necessary.
ObservedRow follows from the game and starts on d, unchanged by W.
Apply tag_opening directly. This projection also makes TagRecord.carry
the target carry C_r(X) of #680.

For PaidPaths use paidPaths_of_coordinates. PadCoordinate and
FrameCoordinate are #667 with #680. Prove SignTest directly by
destructing two SignAt witnesses. In ordinaryReply on each side,
#678 rewrites the opening to the witness lookup. The lookup and
tag are shared, so both payloads reduce to the same two binds with
C_b. Do not invoke signTest_of_pair, whose CatalogOn premise asks
for the original member-local table. For Compatible, successful
issue entries have equal grant contributions by #677–678. Apply
the history and pinned-menu comparison of #668 with the common
raw policy and the ordinary hashes recovered off message cells.
This gives equal rule options before tape fallback. The tag used
for these comparisons is still b, not merely its TagRecord projection.

Given nonempty copies this provides desks for any bids. Since
their selector equals the projected selector, the update in
tagLeaf is the identity by record extensionality. Use the Matches
proofs from PaidPaths in installed_tag_projection with the alignment
and observation above. Its rowTest premise is still required.
In particular the desk construction alone gives no bound on
cost or marked mass. The seed-refined population, the joint start
and these replacements need Lean integration.
