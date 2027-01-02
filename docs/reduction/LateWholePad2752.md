# Physical late padding. Combine direct and projected first

This is an alternative inside RP-2. It reuses HeavyExtension2752 on
the original event. It does not require an upper envelope common to
several backward pages. It leaves the incomplete supplier unchanged.

## State and comparison

Fix width u = 16 * 2^k.val and load n in 3..28. For each j from 32
through 43 take h = min 11 (45-j). The event of interest is

    whole j h k n = deepAt j k n ∧ completeAt k a x j h

pointwise in the helper bucket a and target x. Let C(k,n) denote the
sum over these j of occurrenceCost of this event times scale k (n-1).
Here scale is the one in Uniform2754ChainLateProofDefs, so the
weight of the probability is W(k,n) including unitCap once.

By OrbitBill.classes, the nine complete classes partition whole.
In direct + projected each part appears once by the ordered split.
Distribute scale and exchange the finite averages and sums. Thus

    C(k,n) = acrossDates direct k (n-1) + acrossDates projected k (n-1).

Do not transport direct alone. The class uses a selected cover whose
length need not be preserved when the helper bucket changes. Do not
transport partialAt by this proof either. Its negative completeness
condition can be destroyed by an extra helper.

For whole, completeness persists. In Alias29ContactsDeepSplit,
completeAt demands blocked for each z. In Alias29ContactsFrontier,
blocked has a witness i, position and helper index, satisfying marker
and covers. Embed the old index by the bucket inclusion. Its site is
unchanged, the target frame does not depend on the bucket, and the
same witness still works. The extension proof for deepAt therefore
preserves whole with the same probability.

Use d = 7 - k.val initial turn bits in HeavyExtension2752, in place of
five. At j ≥ 32 all these turns precede j. The initial position has
u * 2^d = 2048 possibilities before the subsequent fixed turns.
Four forbidden preimages cost at most 4/2048 = 1/512. For n ≤ m ≤ 28
we obtain the following comparison by iterating the indicator bound,
averaging and multiplying by the original weights, which are positive
on the stated finite domain.

    C(k,n) ≤ W(k,n)/W(k,m) * (512/511)^(m-n) * C(k,m).

No independence between the extension success and the old event is
needed. The lower bound on success holds conditionally for each old
witness. Further, each date may use a different successful set of
tickets since the comparison is summed after averaging.

## Endpoint certificates and recomposition

At a retained m, prove the direct inequality with Six.ticks at that
load, handling m below 7 by the existing small direct proof. For
projected use projectedZero where needsProjection fails. Else use
projected_le_censusCharge followed by the corresponding SharedCharge
payment as in projFits_of_tariff. Sum those payments for that one
load and add Six.ticks to get Y(k,m). Restrict the row assembly to
retained endpoints. A call to the original all-load theorem would
bring the deleted suppliers back.

For every n assign the first retained m ≥ n in its block, and round
the right side of the comparison with Y(k,m) up to an integer.
Sum these numbers and add 384789314 for pooled incomplete. Applying
pooled_split backwards gives an upper bound on Edge.late in ticks.
The original small-load-zero treatment below 3 remains untouched.
Keep the projected and incomplete charges distinct even at j=32,33.

## Price

The exact script scripts/LateWholePad2752.py parses Six.ticks and
the individual projected payments, checking totals 723140559 and
89609654. It solves a last-interval recurrence first for fewest
endpoints, then minimizes retained frame bytes by discarding prefix
solutions dominated in both price and bytes. A new interval only
adds costs depending on its own endpoints, so dominance is preserved.
All widths use the same retained load set in this table. The gross
byte column sums absent LateDirectFrames files on the post-RS-08
696ed294df50 tree. It excludes changes to proof files and shared data.

| L cap | certified-price target in ticks from the model | gross raw frame B omitted | retained loads |
|---:|---:|---:|---|
| 1326 | 1390288172 | 568343 | 3,9,11,13,15,16,17,18,19,20,22,24,26,28 |
| 1359.5 | 1424224119 | 620162 | 3,9,12,14,16,17,18,19,20,22,24,26,28 |
| 1445.9 | 1515179391 | 715248 | 3,8,11,13,15,17,19,20,22,24,26,28 |

At 1359.5 this is compatible with the seven S1b omissions from
HeavyExtensionPrice2752, F=1250 and J=2135.5 under the joint receipt
split. At 1445.9 keep the original unrestricted Heavy rows. No
additional outer μG are needed under those conditions. The second
schedule removes ten of 22 direct frame loads. The symbolic extension
argument is shared with H-pad. At most 78 nontrivial or reflexive
width/load transports are needed, using small powers and exact
pooled ratios. Only endpoint proofs should evaluate the backward
pages. The shared incomplete computation remains. A gross frame
inventory is not a packed saving. Potential adapters, cross-load
references, projection sharing and the actual root cut require
validation. No additive credit over other RP-2 proposals.
