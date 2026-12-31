# Keeping the paid search at 2,752

## Approach

Work at the quantifiers of `Trial.Prepared` in
`bramcohen/astra-w18-r9a`, src/ReaderWriterActive2752.lean.
Use one actual paid execution up to its first failed caller or its
selected offer. Save the prefixes before projecting to the public
signing result. This supplies a physical record for comparison and for
the field proof, even if the scan never returns to the same place.

## Estimate

The physical split is exact conditional on the search transitions.
There are three lower requests, at most three successful handoffs and
at most one owner entry per payment. At the owner, the number of
iterations is at most the remaining number of instructions on the
given successful trace. A seek consumes at least one. A callback
consumes a nonnegative number. Thus even a zero-length callback
cannot prevent termination. No numerical error term is needed.

Two qualifications matter. First, a successful final halt can follow
a failed payment, so the cut-free premise of `layer_ok` is unavailable.
Second, a physical zero alone gives no equation for a restricted model
run. That part needs the comparison on the very search just retained.
A constant false retained set would also lose the kept implication.

## Proof

Fix the key, message, hash, boot tree, mark and successful halt T.
Use the real answer at absolute i and the panel line as salt. Use
`planOfRetained` from `bramcohen/astra-w17-r9a-owner`,
src/R9aTraversal2752.lean, with its root and boot evidence. For an
installed retained set K on physical places take its Boolean indicator.
Alternatively it suffices for this message to take the image

    {p | ∃ i < 2^25, pick mark (word i) = some p ∧
                       kept (read P (word i).toFin).1}.

Membership follows by giving i, its bound, the bare pick and the kept
proof. The two place types need no identification. To use this image,
the installation must give a successful picked witness at each such
image point. Eliminate membership and apply that law at its witnessing
index. This supplies the live premise of the plan. The message-cell
equations at this plan are a separate installation dependency. If a
larger installed K is used, the same argument needs image inclusion
and the witness law on all of K.

For each invocation in `Writer.Payments` keep the old scan state,
history, selection and paid successor u. Compose the arrival from
entry with the actual HASH at the scan and the given steps from reply
to u. The suffix from u to T is given. Use `launch_arrive` from
`bramcohen/opus-h1-s11`, src/SignLogCapIssueLaunch2752.lean. Keep the
decoded entry, first request, table, salt equality and both arrivals.
The request counters are 2^25-(i+1) and 26-(j+1). The guard j < 15
does not change the second counter.

At request s for layer l apply `Offers.request_steps` to that request,
its counts and its `SearchAfter`. Keep all three inputs together with
the returned report at t, preservation and output counts. Keep the
span, whose path projects to an instruction prefix and a query prefix
with the same endpoints and length. Projecting the instruction prefix
gives arrival from s to t. Peel it from the given suffix by determinism
and compose it with the prefix from u. Split the report tag.

* Four gives a rejecting path by `lower_back` and `four_path`.
  The arrival at T and `halt_post` make that impossible.
* Zero gives `Back` by the same lower return lemma. Stop here, retaining
  this entire record with every earlier successful record.
* One gives actual steps and a handoff by `PathWindow.report`. Keep
  the pair data, handoff, following checkpoint and steps. Transport
  counts by `handoff_counts` and salt by preservation and
  `SameSalt.lower`. Compose and peel the steps. Repeat at the following
  request or pass the ring to the owner.

The resulting alternatives have respectively zero, one or two
successful handoffs followed by a zero, or all three followed by a
ring. Adjacent records share a state variable. This rules out
combining an operand from one invocation with a return from another.

At the ring obtain the failure frame by `ring_frame`. Index a finite
owner history by its first and current state. Start with the empty
history. Extend by the actual positive seek and, for an offer, its
callback prefix and result. Carry the seek invariant at a resume.
Flatten the given arrival with `Ticks.of_path`. Induct strongly on
the remaining ticks using `Positive.lt` for the seek and `Ticks.peel`
for the callback. Keep the endpoint of each segment on the same
suffix to T. For a caller exit use its owner row and frame.
Four contradicts the halt as above. Zero gives `OwnerFrame.back`
and the owner stage. On selection retain the offer at its actual
salt, with its arrival from u and the history leading to it. Compose
with the prefix from entry. This argument needs the physical seek,
resume and selected-offer constructions before their projections.

For comparison let B3, B2, B1 be the success bits of r3, r2, r1 in
the target stages at this salt, word and place. The needed local
comparisons are the following.

| Physical record | Earlier bits true | Required model fact |
| --- | --- | --- |
| HT2 | none | B3 is true exactly on tag one |
| HT1 | B3 | B2 is true exactly on tag one |
| HT0 | B3, B2 | B1 is true exactly on tag one |
| owner zero | B3, B2, B1 | r0 returns none |

It suffices to prove these on the unmasked program at the startup
state and use `Started.result` with `Reached` for the outcome.
For a lower row the tag implications of `Retry.MatchReport` give
the two directions once the input target and base run are identified.
Use its chosen-target equation on the actual handoff for the next row.
Induction through the saved ones gives precisely the earlier bits in
the table. A zero contradicts tag one, hence the corresponding bit
is false. Unfold `Stages.outcome` through those tests, or the final
none, and use `compose_eval`. The result is the failed stage at this
row. Pair it with `selectPhys_some` to obtain the plan's failure
predicate. This proves the left payment disjunct without any premise
about earlier misses.

On selection the offer and arrival are unconditional. Only inside
the retained implication apply the service field comparison for
every compatible tail at the same offer. This supplies the right
payment disjunct, including when the winning place is inactive.
Together with the installed cells and the image argument this is
the required preparation.

## Lean cost and remaining inputs

Split the development into single-row extraction, three-row composition,
owner induction, stage evaluation and panel assembly. Use proposition
records for prefixes and keep machine evaluation opaque. Each layer
uses one already proved step theorem. Only the tick argument recurses.
No enumeration of words, histories or places is needed. Check modules
separately with the project resource limits.

The physical searches, comparison of their tags and targets with
the model, installation witnesses, and service field comparison are
distinct obligations. A statement conditional on these inputs does
not establish their existence. In particular neither a row supply
alone nor the final packed output recovers the retained records.

## Direct comparison at the banked entry

The lower comparison can use a stronger physical search already
available on `bramcohen/astra-w17-r9a-owner` in
src/SignLogLowerReturnDone2752.lean. Work before the projection to
`lowerBodyBank`. At an A5 paid call with TopBank on the old scan,
`physicalLaunchGoal` supplies ordinary steps from the paid successor
and the full launch. At each incoming checkpoint use
`entryOfIncoming` and `lowerReturns` at the actual hash. Keep its
prefix, report and alignment witnesses. Applying `productOfReturns`
alone would hide the chosen caller behind another existential.
Instead fix this caller and keep the match implications on it.
In the zero case the base zero prefix and four caller instructions
prove the base cannot succeed. In the one case the selected base
succeeds, both selected traces are the same list and `same_target`
applies at the path cut. These are the two branches of the proof of
`productOfReturns` in src/SignLogA5Returns2752.lean.

For a single layer use a family of places f, base index j and chosen
index k. The flag of selectLeaf is the test for success of the base
run by the record value equation. On success the query inclusion
gives `trace_subset`, hence `leaf_eval` identifies the target with
the chosen run's readTarget. Cut the physical path at its last tree
instruction and apply `suffixCounted` as in src/SignLogA5Lower2752.lean.
Keep the actual pair data, frame, handoff and prefix. The target at
the cut is the chosen value by the match implication, and the
handoff preserves that word. The tree prefix from the incoming state
through the caller to the cut is within allowance, so `TreePath.result`
identifies that cut with the evaluated treeRun. This gives nextReady
for the next invocation with the same target. Specialize to the
families (0,0,c,d), (0,b,c,d), (a,b,c,d), each varying only the first
displayed letter. In each family j is zero and k is the corresponding
letter of the paid place.

The evaluated startup and the restricted startup are compared only
at the end. `launchVisit` gives Reached and the start field of the
paid call gives `Started.result`. Thus the three comparisons above
may all use the actual hash. No equality of arbitrary unmasked and
projected traces is required.

There is a remaining premise at this interface. `ScanB` carries
TopBank in addition to ScanAt. An actual banked induction preserves
it at retries by `retryProgressB`. An application at the universal
quantifiers of Payments must still obtain TopBank on every arrival
to which it applies, or give an independent comparison there.

## Banked scan and owner return

To carry the bound at each reached payment, strengthen the scan
induction itself. Use the same ScanB as the banked signer. At boot
start at the actual returned tree and use the bank bound there.
Follow the boot steps to the first scan while keeping its arrival.
The bank is preserved by the frames of the direct and marked skip,
as in `Banks.direct_exact` and `Banks.marked_exact`. On the physical
zero branch require TopBank at that caller. The four caller steps
leave memory unchanged, and the failure write only changes history
addresses. Its frame therefore preserves the bank. Instantiate the
AfterWrite continuation with ScanB on the extended list, using
`ScanB.reenter` at the restored scan. This gives a literal prefix to
the new cut, including the rejection alternative when the guard
closes. The successful halt eliminates that alternative. The same
fuel induction on the remaining absolute indices proves Selected
with exactly the original Plan.Past, payment ordinals and scan cells.
The banked payment and preparation hypotheses suffice to repeat the
reply theorem. This proves no claim about a hypothetical unbanked
arrival outside the induction.

At the owner keep the paired search before the typed projection.
Use the same finite induction as `A5.Live.pairedSeeks` in
src/SignLogA5Induction2752.lean. Strengthen its budget conclusion.
On failure both local retry cuts have parameter 49. This holds
at the heap miss and at the failed callback by construction. The
only possible constructor at 49 is a zero at the caller. On success
retain the physical offer input, the chosen callback, its owner
inputs and high frame. The two stored salt limbs at the ring come
from Front.salt. SearchStart.storage preserves their addresses and
OwnerInputs preserves them to the offer. Apply the saved slots and
header at that operand, the physical choice bound at the high frame,
and the source ranges at the selected menu. Together with the
chosen callback these give Offer at the actual salt. Preserve the
witness under prefix composition. The size induction and all step
bounds are unchanged since these facts concern the same endpoints.
A paired zero in the reference run implies the absence of issuance
by the owner cut and log result lemmas. Combined with the earlier
three true flags this identifies the owner failure of the visit.

This specialization applies to the search with both actual and model
operands in the A5 front. The independent positive-seek induction is
also useful for a search supplied one callback at a time. Its generic
transition hypotheses alone do not provide the model comparison.

## The concrete kept predicate

At h = 197 and T = 75723 the two place aliases both expand to
S0 (Fin 512). The good tests coincide since 29 times 197 is 5713.
Project the accepted answer to its two low coordinates and the joined
input (i,j,k) of widths 4992, 2160 and 5713. The parsers have the
same limb split, quotient and low token at this point. In the signer
layout the rectangle index is

    i + 4992 * (j + 2160 * (k % 29)).

In the reader it is

    (k % 29) * 10782720 + j * 4992 + i.

These naturals agree by distributivity. Applying point at that same
index gives both weighted coordinates, while the two low coordinates
are unchanged. Thus every bare pick of p makes the reader return p.
Use the indicator of the installed kept predicate on these places
and rewrite by this equality to prove the kept implication. The
successful picked visit for each kept place is still a separate
installation input. No enumeration of the 256-bit domain is needed.

## Keeping the selected input and readiness together

Use the retained traversal in SignLogA5Induction2752.lean and
SignLogRetainedHead2752.lean on bramcohen/astra-w17-retained-join.
Carry the readiness of the last lower handoff alongside Launch
through the receipt induction. The success witness quantifies the
paired search states once. Its Held, Roots, OfferReads and completed
callback all refer to the same input and its hit bit is one. Thus
Front.keptHead applies at this very input, without comparing two
existentially chosen searches. The record adds no machine steps.
The prefix before the callback and the callback prefix still compose
to the original length. On a miss keep the stronger 49-step cut
so the resumed scan has the zero caller required by Back.

For each lower handoff keep the archive and selected upper callback
from AlignedAt. Carry BankFrom through the protected high interval.
The two extensions refer to the original paid state and so can
be passed directly to the next readiness proof. Their projections
give the previous size bounds.
