# Owner first-pass execution at 2,752

## Approach

Use the order of the remaining packets as the induction variable.
At an offer the actual packet reply must equal the current element's
answer. Keep the carry, refusal count and number of offers alongside
the stopped prefix. The owner screen can be vetoed by twins, so
require absence of a veto at a winning first-pass callback.

## Estimate

The owner offer takes 22 steps to submit, 17 to pack and one HASH.
Decoding takes at most 12,200 further steps and the return at most 25.
Thus 1,150,000 offers cost at most 14,104,750,000 interpreter steps.
Even with 700,000,000 other steps and an 84,845-step typed return
this is below 67,017,582,400. This allowance is for the isolated
owner program. The physical signer uses a separate paid bound.

## Proof

Write r for the refusal count and m for the remaining offer slots.
Assume the pure list wins with budget 14−r. The head callback's
status is either one or zero by the owner gate. In the first case
the no-veto condition gives a selected return. The typed pack path
then reaches a successful halt. In the second case the suffix is
nonempty and still wins with the updated budget. Since the list
fits in m, the debit cannot use the last slot. The only possible
exit is a resume. Use the updated refusal word and slot count for
the inductive call. Concatenate the stopped prefixes, retaining the
same hash and exact header answer. An empty list cannot win.

Therefore a missing output from the isolated owner program implies
a loss on the ordered packets, conditional on the physical traversal,
the callback steps and the data needed to type a selected return.
