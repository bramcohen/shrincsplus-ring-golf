# From a paid visit to the verifier on the issued bytes

[SignPaidVerifier2752](../src/SignPaidVerifier2752.lean) follows the selected
salt through the owner scan. The signing and verification statements
use the same fixed HASH function `q`. The result is conditional on the
intervening part of the owner traversal and the pre-offer memory
invariants described below.

## Winning callback

In `Signer.Scan.Stores.OwnerOffer.Batch`,
[Winner.ready](../src/SignWinningEmit2752.lean) uses the recorded
caller link to identify the callback site for the digest profile.
`Winner.emitted` uses the successful return in the scan to obtain
the screen verdict and retained answer via
`Done.selected_iff`. Its `PackInputs` argument contains the path and
menu links, bounded records, the old zero pads and the source bounds
for packing. These conditions only involve data available before the
callback. The proof derives the output signature and verdict.

[Winner.issue](../src/SignWinningVerify2752.lean) combines the execution
prefix with that callback through HALT. A prefix of `b` compressions
gives `b + 1` in total.
The bound of 97,339 cycles applies to the last callback through
HALT. The prefix contributes its own steps and cost.

`Issued` reads the 2,752 bytes at offset 80 of the final machine
state. It gives a [decoded signature](SignerVerifier2752.md) with
the selected digest, position and mark. Its fields are the ones
the owner emitted. For every supplied public key, verification of
this message and these bytes succeeds exactly when the reference
candidate evaluates to that key. Acceptance uses exactly 2,257
compressions. Proving the candidate equals a key produced by key
generation remains separate.

## How the prefix is charged

[Prefix.Winning.verified](../src/SignWinningPrefix2752.lean) splits
the offer scan at its actual winner. The two child batches cost
`x` blocks in total. Earlier offers cost `k` and the
last offer costs one, so `y = k + 1`. The run up to the offer costs
`work + (x + k)` and the issued execution costs `work + (x + y)`.
The proof preserves the same salt in the offer state and the state
with the saved pair restored, and gives equality of their queries.
`Prefix.Both.verified` also includes the third menu dispatch, which
costs at most one more block.

## Paid visit

`Signer.Scan.Attached.Route.paid_to_return` starts with a live
paying visit at slot `2^25 - (n + 1)`. It uses the loaded message,
the menu and heap assumptions, the projection and storage conditions
and the lower tree calls (`SaltCalls`). The result is a `Piece` with
allowance

```
allowance budget (RingRows.price (height p).value.toNat 44) + 149 + cap
```

The scan may already have closed or returned an earlier retry.
On reaching `AtThird`, `ToFull` still requires the intervening run
to the right full handler, preservation of owner inputs, the child
layouts, control, caller and sufficient room for the run and
remaining scan. `FromThird` then records the actual return with the
same salt and distinguishes retry, rejection and a winning offer.
In that last case the packing conditions at the identified offer
imply `Issued`. This leaves establishing those conditions from
startup, closing the intervening traversal and proving honest
key agreement to subsequent work.
