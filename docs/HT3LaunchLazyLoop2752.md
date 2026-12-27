# Repeated visits to a lazy HT3 row

[Lazy.initial](../src/HT3LaunchLazyInventory2752.lean) derives an
`Inventory` from `Loaded` for both images. At the first seek on frame
256, frame 512 contains one record and all other nonroot lists are
empty. The inventory relates each current length to START and END.
`LiveHeap` allows changes to the doublewords for START/END and STEP/CUR
while retaining the other installed frame fields.

[The list layout](../src/HT3LaunchLazyPool2752.lean) accounts for
72 bytes per slot across two record arrays and two index arrays.
For every installed frame the first record array fits before the
next frame's allocation and below the signer marks.

## Inputs and exits

[Demand](../src/HT3LaunchLazyDemand2752.lean) uses the draw index,
STEP parity and partner count already consumed. `request` computes the
addresses from those indices. The drawn slot must exist and the other
child must have the eligible prefix. The inventory supplies alignment,
bounds, LIMIT, links and modulus for the [single visit](HT3LaunchLazy2752.md).

[Arrival.dispatch](../src/HT3LaunchLazyDispatch2752.lean) handles the
two ways to enter. A child return needs a reserved output slot. A seek
with a saved CUR checks capacity before looking at the next partner.

| Outcome | Next PC relative to seek | Change to lengths | HASH blocks |
| --- | --- | --- | ---: |
| Full at seek | Instruction 159 after four steps | None | 0 |
| Exhausted | Instruction 0 with STEP advanced and CUR clear | None | 0 |
| First equal label | Instruction 18 with CUR past the match | One more record in this frame | 1 |

[Round.keep](../src/HT3LaunchLazyCarry2752.lean) preserves every other
frame's STEP/CUR and record area. [Work.trans](../src/HT3LaunchLazyResume2752.lean)
composes verified intervening executions protecting a suspended frame.
`Round.work` gives this guarantee for a visit to a different frame.

## Repeated search cost

Use [begin_row and Progress.advance](../src/HT3LaunchLazyLoop2752.lean)
to account for any number of returns. A hit yields a shorter suffix and
a continuation for verified caller work returning to the same seek.
Each visit retains the mark bank. Caller instructions and blocks add
separately to the row's charges.

With `r` partners remaining initially, capacity `C`, initial output
length `n` and `h` hits, the local instruction count through a stop
is at most `30 + 4*r + (78 + 7*C)*h`. Here `h ≤ r` and `n+h ≤ C`.
The local cycle charge adds 147 per hit. The bound charges the four
steps of each partner test once across all visits. The caller must
still supply the intervening execution and the return to seek.
