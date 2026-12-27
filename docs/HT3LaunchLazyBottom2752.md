# Lazy HT3 descent and bottom joins

[Asking.bottom](../src/HT3LaunchLazyBottom2752.lean) runs either image
from a lazy seek on any frame 206–411 through one pair insertion or the
full branch of a tip. The fixed HASH is arbitrary. The inputs are
`Loaded`, the [current list inventory](HT3LaunchLazyLoop2752.md), and
[Asking](../src/HT3LaunchLazyDown2752.lean). This means CUR is clear,
there is room in the parent, and STEP agrees with the two child lengths.
At STEP `2*k` both have length `k` and we draw on the left. At
`2*k+1` the left has length `k+1`, the right has length `k`, and
we draw on the right.

## Execution

* `Asking.down` takes 18 instructions on either side at frames 2–411.
  `Asking.returned` accepts verified child work that protects the parent
  and supplies the new record.
* [Inventory.tip_input](../src/HT3LaunchLazyTipInput2752.lean) derives
  the header, triple address, limits and output slot for frames 412–823.
  [Inventory.fill](../src/HT3LaunchLazyTip2752.lean) appends at any of
  the five slots in `68 + scanSteps` instructions, at most 101, with one
  HASH. It preserves all other frames' counts, STEP/CUR and record areas.
* [Asking.pick](../src/HT3LaunchLazyPick2752.lean) and
  [Picked.visit](../src/HT3LaunchLazyVisit2752.lean) combine descent,
  tip append and the actual partner search. Exhaustion clears CUR and
  advances STEP. A match inserts a pair and saves CUR past the match.

Every append consumes one free tip slot. A miss therefore strictly
decreases `10 - (left length + right length)` even with arbitrary older
labels. `Finished.bound` retains the inventory and signer marks.
`Finished.work` protects every frame outside the parent and its two tips.

| Outcome | Keygen PC | Signer PC | HASH blocks | Maximum instructions |
| --- | --- | --- | ---: | ---: |
| Return with one pair | `0x13c4` | `0x5a84` | draws + 1 | 160 × draws + 139 |
| Reach full tip | `0x15f8` | `0x5cb8` | draws | 160 × draws + 22 |

Here `draws` counts appended tips. Cycles equal instructions plus
147 per HASH block. At most ten tips can be drawn, giving at most 11
blocks, 1,739 instructions and 3,356 cycles for the request.

## First loaded join

[first_join](../src/HT3LaunchLazyFirst2752.lean) starts directly from
`Loaded` at frame 256. The label in frame 512 survives the draw at 513.
Both labels are zero, so partner zero succeeds. Descent and tip take
90 instructions, and the search and pair insertion take 72. This adds
162 instructions, 456 cycles and two blocks to the 380,724-block
[loaded prefix](../src/HT3Launch2752.lean). The resulting inventory
has one record each at 512, 513 and 256.

The loop stops at the full branch or at the return instruction with a
suspended row. Handling the full branch and composing repeated calls
at higher frames still require separate execution proofs.
