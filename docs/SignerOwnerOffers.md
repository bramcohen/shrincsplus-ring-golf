# First-pass owner offers in the 2,752-byte signer

[FirstOffers.loaded](../src/SignOwnerHitRoute.lean) starts at the installed
`Route.Search` with the live scan invariant and `Route.SaltRecords`.
It runs the [owner search](SignerOwnerService.md), issues callbacks on
root hits and resumes on declines with remaining credit. It takes the
HASH function from the live scan. No proposed pair, intermediate run,
callback outcome or number of declines is an input.

## One root hit

[RootHit](../src/SignOwnerHitEntry.lean) includes a starting partner index
so that a second offer can occur on the same row. The drawing and partner
counts and the inventory's list bounds show that both `x17` and `x18` point
to aligned 32-byte records in `[0x104000, 0x800000)`. The BEQ at seek
word offset 90 takes one instruction to jump to the offer code. It keeps
all registers and memory. The [loaded callback](../src/SignOwnerHitResult.lean)
gets the HT0 count table from the scan data and the return link from the
saved control state.

[Dispatch.cost](../src/SignOwnerHitCost.lean) gives the evaluated execution
for every continuation fuel, using the same endpoint as `Dispatch.run`.
The counts below include the BEQ.

| Counter and callback | HASH blocks | Cycles |
|---|---:|---:|
| Empty | 0 | 6, with exactly 6 instructions |
| Paid, failed HT0 draw | 1 | At most 268 |
| Paid, successful HT0 draw | 1 | At most 3,695 plus 20 times `(OfferZero.selected (Callback.index reply)).1`, and at most 12,395 |

The paid path has an instruction count no greater than its cycle count.
The draw test is distinct from the subsequent screen and first-pass
twin veto.

## Repeated calls and exits

The [callback frame](../src/SignOwnerHitKeep.lean) preserves the owner
heap, both salt words and the path records. A continuing callback restores
the root seek, HASH ports and cursor. [Restart.run](../src/SignOwnerHitResume.lean)
executes the remaining suffix or changes children after a row of misses.
[FirstOffers.loop](../src/SignOwnerHitLoop.lean) terminates on the decreasing
offer counter, including when successive matches consume no further list
slots. The [path accounting](../src/SignOwnerHitPath.lean) separates the
list allowance from the actual number of paid offers, which equals the
decrease in the word at `0x100010`.

`FirstOffers.bounded` retains the exit state and shows that the path's
block allowance plus the remaining list allowance and offer credits is
at most the installation allowance plus the starting offer credits.
The ordinary cost of the whole search remains existential. The theorem
reads the starting counter at seek and leaves its setup value separate.

`FirstOffers.loaded` applies the retry or stop continuation where needed.
A selection retains `Issued`, the returned child values and the typed
records at the winning offer and its return. A full frame retains the
owner context, actual saturated index, prepared heap and records at word
offset 150. [The full handler](SignerOwnerFull.md) continues from this
state, including when a descendant fills before the right child of the root.
