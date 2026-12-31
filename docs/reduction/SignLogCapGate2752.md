# The callback decision and the remaining refusal budget

## Approach

Compare one machine callback to one list element, before any route
through the next search. Both callback families implement the same
test. A carry match is required before the screen can accept the offer.

## Estimate

The refusal counter starts at zero. Below 14 its increment in a
64-bit word agrees with the natural number increment. A rejected draw
that would reach 14 cannot belong to a list run ending in success.
A nondraw preserves the counter.

## Proof

Expand the verified decoder and compare the carry and screen fields.
A successful list run either accepts the current element or has a
nonempty successful suffix. In the latter case the machine status is
zero and the suffix has the budget determined by the updated counter.
The statement is at the callback boundary. A caller using it to select
children must also rule out a veto on a successful answer.

## Lean

SignLogCapGate2752 supplies the shared gate lemma and its upper and
owner specializations. The script checks all initial counters and
short answer sequences against the recursive list semantics.
