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
