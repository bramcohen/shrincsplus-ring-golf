# Charging HT3 lookup work to occupied slots at 2,752

## Approach

Separate turns that take at most eight ordinary steps from turns
that enter the old-record lookup. In the latter case the machine
either appends a reused record or reaches the hash request with
an available slot. Track this distinction in the dispatch proof.

## Estimate

For r old records the existing turn limit is 7r + 16. Charge
eight per turn and reserve 7r + 8 per newly occupied slot. A new
pair may also need 7(r + cap) + 58 steps for its hash and reply.
No assumption on labels enters this bound.

## Proof

Use the branch split of HT3LoopStep2752. On a label mismatch
the two query constructors contradict the mismatch. The remaining
actions use five, six or eight steps. On equality, an old record
extends the list by one, even on the last available slot. If no
old record matches, dispatch to the pair request.
