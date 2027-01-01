# The first full owner frame in the 2,752-byte signer

[FirstOffers.loaded_through_full](../src/SignOwnerFullRoute.lean) starts
from the same installed search, live scan and typed records as
[FirstOffers.loaded](SignerOwnerOffers.md). It continues through the full
handler when any non-root frame reaches its list limit. It uses the
return address and control pointer already proved by the scan. It needs
no hypothesis about which frame fills first or the value of the twin flag.

## The two destinations

[Saturated.dispatch](../src/SignOwnerFullGate.lean) executes the code
at word offset 150 from the owner seek. Both paths take exactly five
instructions, five cycles and zero HASH blocks, preserve all memory and
retain the control pointer and owner base. `Gate.eval` gives this cost
for any fixed HASH function and trailing fuel. `Gate.destination` proves
both directions of the correspondence between `x26` and the next PC.

| Incoming `x26` | Destination | Result |
|---|---|---|
| Zero | Owner seek | `x7 = 1` and `x4` points at the last leaf |
| Nonzero | Saved owner link | `x10 = 0` and the existing retry continuation applies |

[Prepared.last](../src/SignOwnerSeekPhase.lean) comes from the installed
seek and tracks `x28` through menu calls, row scans and insertions.
[Dispatch.restart](../src/SignOwnerHitResume.lean) recovers it from the
register snapshot after each continuing callback. Thus the handler can
copy the correct last-leaf pointer to `x4` even if a different frame was
full. The frame indices are 31, 63 and 127 for heights 4, 5 and 6.

## What remains at entry

[Second.leaf](../src/SignOwnerFullStart.lean) identifies a non-root leaf
with owner number `h.count - 1` and bounds its occupied and remaining
slots together by 616. The leaf may itself be full. The new seek retains
all first-pass list sizes, inner phases, menu parameters, HASH ports,
loaded control state, both salt words and typed path records.

The route still permits a winning first-pass callback, a retry or a closed
stop. It retains the bound of `allowance (Route.height p) + credits t`
HASH blocks from the initial seek state `t`, using the actual incoming
credit word. Ordinary cycles for the whole route remain existential.
The clean path ends at the second-pass seek. Repeated mode-one menu calls
and pair processing remain open.
