# RL-12.7 — the selected caller suffices on a kept place

At `42587d19c1f4e97d76f4496c8fe3d36f70b8bdbc` fix the placed source of
`posteriorPlacedSourceWith`. For a place p define Reach(p) by
`HasCappedVisit` with its last conjunct (the successful evaluation of
the selected visit) removed. Keep the fitted trial, the active menu at
p, the message, the entire `CappedVisitPrefix`, the current active
indices and the answer selecting p against the current history.

The exact claim is

    Wins(p) ↔ p ∈ shiftedKeep ∧ Reach(p).

This extends the first-selection result to every active prefix,
including earlier paid failures. It does not say that an arbitrary
frame selecting p occurs along a reachable signing prefix.

## Counts and approach

Constants measured from `SignLogCapPotential2752.Active` are D = 2^21,
N = 16 D = 2^25 and K = 15. A skip adds one to i. A failure adds
one to both i and j. Thus at a live selected caller there are exactly
i earlier steps of which j are paid failures, with j ≤ 14 and
i + D j < N. The induction uses the actual cap at each prefix. No
new execution cost estimate is needed, because the last step reuses
`wins_at_capped_visit`.

## Recovering the scan

Take the returned top computation from the fitted trial and use the
same tree throughout. Induct on the prefix with current activity as
an implication premise. Produce an actual `ScanB` at those indices
and that history. The initial case is `arrivedBank`. For a skip,
apply `dispatch_banked`. Selection is none, which excludes the paying
case. The resulting cut cannot be closed since the new indices are
active. For a failure, selection excludes a skip and determines the
paying place uniquely. Build the `Paid` record from this dispatch,
the current scan and the original startup evidence.

Use `paidSplit` on this record. A returned offer would imply a
successful visit by `ReturnedOffer.visitSuccess`, contradicting
the prefix's failed evaluation on the very same inputs. The other
case supplies a caller zero with a failed stage. Injectivity of the
left sum constructor identifies this stage with the recorded stage,
so the history agrees, including its head. The banked zero return
reaches the cut for this extended history. Again the active bound
excludes the closed arm. This argument needs neither a successful
halt nor an assumption that the dispatch is already on a winning run.

## Discharging the last evaluation

At the selected prefix use the same dispatch argument once more.
The current paid record has the trial key, message and hash, the
actual salt and answer at i and the selected place p. Membership in
shiftedKeep gives the clear condition. Use the placed source read
alignment and the banked record in `ringCut_of_paid_direct_clear`.
Its eligibility proof and the active menu supply the observation
at the physical owner. The existing offer theorem then gives a
returned offer. Its visit success is exactly the missing last
conjunct, with no change of trial or prefix. Apply
`wins_at_capped_visit`. Conversely a win supplies measured keep
and the prefix by the existing forward receipt and capped trace
theorems.

Consequently on a live frame with equal normalized marks, the exact
remaining condition is Reach(p) for every kept place picked at the
frame. This is an existential over signing messages. It does not
require using the queried frame as the successful visit. The
off-window obstruction in `ReaderOffWindowFrameObstruction2752`
still applies to unrestricted snapshots. A consumer must supply
reachability for its own selected places or restrict its use of
frame equality.

## Which consumer needs reachability?

Consider the placed row with only its acceptance predicate replaced by
A. Require agreement with the measured decoder on every salt and
message at a live snapshot with equal normalized marks. Also require
A to admit each winner and reject each selection earlier than the
winning index on a reached run. This is the installed PrefixMask
contract. The approach is to test it directly on shiftedKeep.

The estimated extra cost in the execution is zero queries. This is a
choice of predicate in the proof. The measured index bound in Before
is i < 2^25, and its earlier witness has k < i. Hence k also satisfies
the bound for fitted_pickAt_eq. Only one frame per such witness is
needed, at the source salt of k and the same message.

For a fixed A, compare the two options at that frame. Each is either
empty or carries the observed word. The marked pick is common, so
equality is equivalent to agreement of A and shiftedKeep on the pick.
By fitted_pickAt_eq and placed_frame_word the earlier witness picks
exactly the earlier place there. Thus every earlier place must be
outside shiftedKeep if any such A exists. Conversely all winners are
already in shiftedKeep by the placed forward theorem. If all earlier
places are excluded, take A equal to shiftedKeep everywhere. This
gives both the prefix contract and equality for all frames.

In particular, if no place wins, there is no reached run, since its
output place would win. No earlier place then exists either. The keep
predicate works in this case even when individual accepted frames
cannot be reached. This separates the two consumers. The Wins row
requires reachability of every observed kept pick. The prefix contract
requires exclusion of earlier kept picks. For general snapshots that
exclusion is still a gap. An inverse-table mask for a different
decoder does not by itself identify the measured keep predicate.

## Discharging the earlier exclusion for the placed table

Adapt the first-trial argument of astra-w23 in ReaderPosteriorPrefixMask2752
to the placed hash. The preceding gap can be addressed without assuming
agreement of all scheduled replies. Keep the schedule attached to the
placed table and transfer only direct and endpoint reads. For the
inactive owner transfer the vector separately. The measured low byte
of both deep and ring queries is 231 by deep_low and ring_low. The
only bytes that can change under placement are 0 and 4 by
placed_eq_reference_of_other_byte. Thus all deep and ring reads agree.
The estimated cost remains zero additional execution queries.

Suppose a reached run had an earlier kept selection. Use makeShot to
replay that selection as a first trial. Its ring background gives the
coefficient, schedule and direct reads. Compose the direct reads with
placed_eq_reference_of_direct. Use undo_placed_endpoint at the top and
at the three lower layers. The forward top record and the clear part
of keep now give the ring cut and its exact owner carry.

For an active menu use the placed active observation at that cut.
Otherwise the menu records the leaf. The inactive vector therefore
agrees with the placed vector. Deep reads determine ordinary zeros,
and ring reads determine the labels and tuple there. Their equality
transfers the vector to the reference table. The quarter shift
identifies it with the canonical focused vector. Public reads are
direct, and the first-trial hash changes none of them. Consequently
a zero owner return contradicts the successful focused first test
from keep, by mixedZero. Both cases supply an offer. Normalize that
offer at the earlier index. This contradicts the blocking condition
of the reached run.

This argument applies to the placed PrefixMask consumer. Live frame
agreement still requires equal normalized marks. It supplies no
reachability witness for the row that accepts exactly Wins.

## Exact mark requirement

One can check less than equality of the two mark functions. For a
live frame let L and R be the normalized placed and reference pairs.
Check the opposite-child token only at a kept place selected by at
least one of L and R on the observed word. This condition is both
necessary and sufficient for the placed keep service to agree with
the measured decoder. The estimated added query count is zero. The
measured split in Top.markFor is at leaf index 256, so over all
frames this checks at most two token equalities.

Indeed, an invalid word makes neither selection. For a valid word
its layout supplies a single place p and a single token t independently
of the pair. Both sides reject if p is outside keep. Otherwise each
side returns the word exactly when t equals its own opposite-child
token at p. If either succeeds, agreement says both succeed, forcing
the two tokens to agree by transitivity. Conversely equal tokens at
such a place transfer success in either direction. If both fail,
agreement holds without comparing any token. The same criterion for
every frame follows by universal quantification. Establishing these
equalities on the actual observed support remains a gap for a decoder
whose carry is computed from the reference table.

## Every live frame admits an off-window discrepancy for Wins

Approach. Supply both missing words to the off-window splice of
ReaderSnapshotFrameOutcome2752. The estimate is zero additional
queries. This is a statement about possible snapshot tables, with
no lower bound on the probability of the splice.

The following constants are measured from Alias29Masks.usable,
Uniform2752DigestLayout.good and the salt window in
exists_off_window_frame_mismatch. Usability gives a surviving
raw mass of at least 29 × 2787157849860. Expanding live_eq, if no
place survived then each summand would be zero. Fix a surviving
place. Its multiplicity is one of 745, 820 and 828 by Alias29Map,
so all auxiliary fields admit zero. Give the packet those fields
and the exact reference mark. Invert layout. The resulting word
is good and picks that place. The live decoder therefore returns
the word. Conversely, for the all-ones word, the measured integer
quotient (2^50 − 1) / (39 × 135 × 255^3), rounded down, equals
12896, violating the strict cutoff in good.

For each message the existing splice places the accepted word at
one salt outside the first 2^25 trials and puts the invalid word
everywhere else. It keeps the raw table, private coin, both normalized
pairs and frame liveness fixed. The signing service based on Wins
returns none at the selected coordinate and the decoder succeeds.
Thus liveness alone cannot give unrestricted readback on all tables,
even when the two original pairs agree. This does not rule out an
argument restricted to reached observations or the separate keep mask.

## Which marks are required over all message tables?

For one fixed live snapshot, compare the placed keep service against
the reference decoder after replacing just the message coordinates.
The estimate is zero extra signing queries. For this universal comparison,
equality of the two opposite-child marks is necessary as well as sufficient.

Each side of the split contains a surviving place. To see this, add
the other side to the top exclusion set. The measured cardinalities
from the leaf type and the split at 256 are 256 and 156. Thus the new
exclusion set has size at most 261, including the original five.
The measured lower bound from Alias29.loss by integer substitution is

    29*2826625351680 - (614407+512*145)*(29*36)
      - (12+512*261)*(512*(29*4992*6)) = 22536281504628.

So even this restricted sum has a nonzero term. Apply this once to
each side. The tighter usability bound is only used for the original
frame. The artificially restricted mask need not be usable.

For either surviving place take the word given by exists_picked for
the placed pair. Use it at every message coordinate. The splice leaves
both normalized pairs, row decisions and liveness unchanged. Universal
agreement implies the reference token equals the placed token at that
place. The two witnesses cover every possible packet because markFor
only tests which side contains the final index. Conversely equal marks
transfer every pick, so the placed keep service agrees on every splice.
The argument does not assume that a splice is in a particular conditional
distribution's support. That support restriction remains a separate gap.

## A posterior using the placed top pair

Approach for the RL-12 consumer check. Keep the measured row decisions,
liveness and observed words. Supply the normalized placed top pair to
the existing decoder, and use that same decoder in the posterior weight.
This defines a separate posterior. The estimate is zero additional
oracle queries in the finite reindexing. No package-size saving is claimed.

Worked argument. Source constants are measured from Snapshot.reference,
Snapshot.placed and InstalledPosterior.kernel. Complete the retained
ordinary table with zero, install the raw bank at secret key zero,
and apply allSched 0 through total. Normalize the top pair and use
the existing default pair when normalization returns none. This is
definitionally the pair of the placed signing source, since completing
the table a second time with every entry present changes no value.
Use a singleton coin to present any complete table as a snapshot.

Splicing message coordinates leaves both normalized pairs fixed by
normalized_top_pairs_eq_of_message_splice, and leaves row decisions
fixed by rowDecisions_splice. So the only varying argument of the
posterior product is its observed word table. The equivalence frameWords
reindexes the sum. Its exact multiplier is the number of 256-bit words
raised to the cardinality of the salt-message product, as in
posteriorProductWt_frame_sum. The generic posterior decoder supplies
normalized weights and the seed and salt marginal for this decoder too.

On a live row the service accepts exactly a pick in keep. The new
decoder asks for a pick with the same pair and accepts on the same set
by allowed_iff_usable_keep. Both outputs are either none or that word,
so equality of success implies equality of outputs. Each decoded slot
has positive mass because its own fiber contains that slot. Therefore
posteriorProductWt_live gives the selector at the exact service output,
simultaneously for every salt and message. The placed keep prefix proof
is unchanged. The prior on selectors here is the one for this decoder.
Transferring the remaining installed proof and its cost bounds to this
posterior is a gap. No equality of posterior distributions is inferred.

## Freezing a placed posterior slot

Use the same retained cells at the sampled seed. The estimated extra
cell count is zero, since the shifted focused footprint is already a
disjunct of seedFoot. Runtime and proof size are unmeasured.

Here is the exact argument. The deep footprint fixes the swap, so
agreement on the pullback of the shifted focused footprint gives
Replacement on the shifted tables. Its endpoints give identical scan
inputs. On HT3 the two restrictions either agree everywhere or match
the same successful partial assignment. In the first case every call
of fullPass is in HT3, hence both reference evaluations coincide by
agreement on calls. In the second case use the launch hash witnessing
the assignment. Every call under that hash has a recorded answer in
topRead, and both restrictions match that answer. On these cells the
shifted tables are their reference hashes. Both evaluations therefore
equal the witness evaluation, including the option result. Mapping the
pair proves equality of normalized placed scans in either case.

The shifted decisions and all message observations are already fixed
by seedFoot. Substitution now fixes the placed posterior weight at each
payload with this seed. The seed and salt marginal supplies equal rank
spaces. On each fixed label, equal payload weights give equal fiber
counts, so the existing rank transport permutes ranks preserving the
decoded payload. This is a statement about the placed kernel across
freezing. Identification with the old kernel is unnecessary here.
The remaining installed service and cost transfer are still gaps.

## Installing the kept row

Take the coin to be the seed, salt and rank of the placed decoder.
Use extra cells indexed by seed and salt only. Thus changing rank
preserves the retained ordinary table by definition. For each raw
draw, label and ordinary table, choose the rank permutation above at
the zero rank. Applying it to the rank component alone is a bijection
with the same weight by uniformity. Independence of retention from
rank identifies the resulting frozen decode with the original decode.

Use the placed source at this payload and update just the acceptance
field to membership in keep. The menu depends only on the row input,
so this update preserves the menu exactly. Pass the resulting row and
the placed hash to fromInstalledRow. Its options field is definitionally
the previously proved service digest. Thus on a live slot the prefix
mask and selector readback hold for this installed record. No additional
randomness is used (estimated additional random bits, zero). Agreement
of the entire service with the required game and its cost is still a gap.

## Reading a frame after a physical write

The installed selector must recover the word on the table after the
measured placement writes its replies. Fix a pad index and any reply
function. The ordinary input agrees with the frozen snapshot on the
sampled seed footprint by retention. The same input agrees with the
written table on that footprint because its cells have no outgoing
link. Therefore all three tables have identical sampled decisions
and observed words. Liveness of the written table transfers to the
frozen one. The installed selector on the installed options recovers
the written word by the live readback theorem. In the inactive case
the decoded payload has no selector, by positive mass and the inactive
posterior formula. This dichotomy is unconditional over the write
function. It does not assert successful readback in the inactive case.
The estimated extra number of retained cells is zero.
