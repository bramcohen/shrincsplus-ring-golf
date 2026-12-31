# From the lower tree request to the stopped report

## Approach

Start at the four launch instructions of each lower tree. Check those words
on the installed signer. The last instruction jumps to its builder. The
ordinary prefix has no oracle calls and cannot trigger the stage stop.

## Estimate

The leaf bound counts an oracle block at 130 cycles. In the stopped
interpreter this costs one instruction, leaving the leaf cycle allowance
minus 129 per block as a fuel bound. The longest combination of launch,
builder and search uses 16,703,961,306 units. The three independent totals
are checked in scripts/SignLogOfferBuilder2752.py.

## Proof

Recover the entry frame and exact stopped prefix to the built state.
The builder trace gives both the residual bound and the ordered calls.
Use the same built state in counted_span. Composition of spans adds the
two cost coordinates and appends the actual query lists. The final report
still carries the status tag and the preserved count table. The input
SearchAfter remains a hypothesis. The prefix ends at resultPC, before
dispatch to a success or refusal stop.

## Lean

SignLogOfferBuilder2752 proves builder_span and request_span.
