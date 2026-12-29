# Transcription cost plan for SignLogHT3WalkReturn2752

The plan for putting docs/reduction/SignLogHT3WalkReturn2752.md into Lean, designed on paper
before any Lean runs. It builds on the first pass in `SignLogHT3Walk*` (HT3FirstPassWalk2752).

## What exists and what is missing

Local code lemmas exist for every piece, generic in the image and the code base. They cover:

* the seek dispatch;
* `batch_draw`, `range` and `partners`;
* `TopBatchDispatch2752` (`full`, `restart`, `filter_run`);
* `TopBatchTips2752` (`finish_list`, `finish_tip`, exact in `n`);
* the `TopCombine*` and `TopBatchNext*` rows and cells, exact in the indices;
* `TopCombineOld` and `TopCombineScan`;
* `TopCombineUse.reuse` and `HT3MatchedUse2752`;
* the root's `offer`, `accept` and `miss` (`HT3RootReturn2752`, exact in `i j`);
* `TopReturn2752.Code.offer`, `Code.selected` and `Code.accept`;
* the bridge `HT3RootScan2752.Accepted.chosen`.

A whole nonroot batch frame is `HT3LoopFull2752.full`. Its `Batch` carries an exact `History`,
priced by `HT3LoopAmortized2752.Batch.amortized_exact`.

Missing pieces:

1. The unified price: counters, the four sums and the bound.
2. The first-pass root exit: offer, then selected or restart.
3. The descending batch induction over frames 822..6, with the heap correspondence of
   SignLogHT3HeapReturn2752.
4. Chosen at a first-pass offer.
5. The prefix binding.

`use_entry1`, `use_finish` and `EntryOut` were not found outside the excluded module family. The
plan uses `TopCombineUse.reuse` and `HT3MatchedUse2752.batch` in their place.

## One measure for both passes

The first pass's `mu` has the shape of the note's account. `stepLeft` is the partner square at
4 per pair plus 44 per draw. The record term is the triangular twin charge plus a constant. The
seek credit (at most 212) is the chain allowance (250). The first-pass bound `μ₀ ≤ 698,789,090`
cannot be added to a separately priced second pass. That would charge the shared squares
twice: about 4.8·10⁹, over the gate. So the plan replaces `mu` by one potential `Φ` with the
note's constants:

    Φ = Σ_{j≥2} 8 (T(2Cⱼ) − T(endⱼ))                    twin loops, T(n) = n(n−1)/2
      + Σ_{joins} 5 (Dⱼ² − ordⱼ)                        lazy and batch partner tests
      + Σ_{joins} 9 (Dⱼ² − (aⱼ Dⱼ + bⱼ)) + 8 · (old pair term)   combine cells and old_pair
      + 850 (2C − I) + 400 (2D − A) + 150 (C − U) + 50 (D − B) + 1500 · frames left
      + chain credit at the control point (≤ 250).

Here `ordⱼ` is the note's ordinal (`k² + i` for even STEP, `k² + k + i` for odd), so a saved
cursor carries its position.

`Φ₀ ≤ 24Q + 14R + 1500N = 4,107,830,338` is a closed form.

* Every first-pass row of HT3FirstPassWalk2752 already has more slack under these constants
  (for example a tip costs `≤ 7c + 93` against `8c + 850`).
* The first-pass event lemmas need no change. Each exposes its cycle bound and its state change.
  A wrapper per row proves `o + Φ' < Φ` from those alone, with no new simulation.

## Modules, in build order

| module | content | declarations | decide |
|---|---|---|---|
| `SignLogHT3WalkSums2752` | `C, Q, D, R, N` as sums over the ten constant rows (`Finset.sum_Ico_consecutive`, `sum_const`); `2D = C`, `2R = Q`; the final inequalities | ~15, each < 15 lines | none over 822 terms; `norm_num` on the ten rows |
| `SignLogHT3WalkPhi2752` | `Φ`, the counters, `Φ₀` bound, sum-update lemmas | ~12 | none |
| `SignLogHT3WalkPhiFirst2752` | the six first-pass rows against `Φ`, the run to the two exits | ~10 | none |
| `SignLogHT3WalkRootExit2752` | first-pass root match → offer → selected (x26 = 0) or `restart` (x26 ≠ 0) | ~4 | none |
| `SignLogHT3WalkChosen2752` | the four Chosen fields at a first-pass offer (stack; bounds by `readable`; selected by `child_eq`; frame by CallerFrame) | ~6 | none |
| `SignLogHT3BatchHeap2752` | the heap correspondence: first-pass `Inv` at loc 159 ↦ `Loop.Input g p m s` per frame | ~8 | none |
| `SignLogHT3BatchDown2752` | descending induction frames 822..6: `finish_tip` / `HT3LoopFull2752.full` per frame, `History` into `Φ` | ~8 | none |
| `SignLogHT3WalkBound2752` | prefix binding: `4,197,830,338`, `499,864`, steps | ~3 | none |

Every module stays under 300 lines and uses only the small existing Fin 412 kernel tables. Each
should check in a few minutes under 6 GB.

## Risks, cheapest check first

1. `Loop.Input` asks for an empty output and `x7 ≠ 0`. After the first pass the record lists
   have prefixes, and COMPLETE is unset. Check `Input`'s fields against the HeapReturn
   correspondence before writing `SignLogHT3BatchHeap2752`.
2. The split with worker 9 at frame 5 (`Bank.Live entry s 5`). The note asks for one account
   with no special tail at frame 5. Either the account stops at the handoff with its unused
   credits passed on, or worker 9's frames 5..2 are priced against the same `Φ`.
3. `use_entry1` and `EntryOut` (named by the note) are not in reachable modules. The plan
   assumes `TopCombineUse.reuse` covers the same path.

## Status (29 Dec, local commits on top of walk-land2)

* `SignLogHT3WalkStart2752`: `Inv.start`, `mu_le` (698,789,090), `beta_le` (59,570).
* `SignLogHT3WalkSums2752`: C, Q, D, R, N and the closing totals.
* `SignLogHT3WalkRootExit2752`: `Exit.root_offer`, `RootOffer.selected`, `RootOffer.restart`.
* `SignLogHT3WalkRunCont2752`: `Inv.run_cont`. The first pass hands the continuation the
  residual `e` with `mu ≤ e + n` at each exit, so the second pass prices against the same
  measure.

Answers from primary: one Φ; stop at the frame-5 handoff and pass `PhiLo`/`BLo` (state
dependent) to worker 9; `TopCombineUse.reuse` and `HT3MatchedUse2752.batch` replace
`use_entry1`/`EntryOut`.

## Φ in terms of `mu`

The first-pass charges are each below the note's constants:

* an insertion at count `n` costs `recCost n = 7n + 435`, against `8n + 850`;
* a draw at STEP `x` costs `stepCost x + 220 = 4(⌊x/2⌋+1) + 264`, against `5(⌊x/2⌋+1) + 400`;
* the seek credit is at most 212, against the chain allowance of 250.

So put `Φ = mu + G`. `G` is a sum of per-index terms in the same counters `(c j, st j, cur j)`,
each antitone along the first-pass moves, plus the second-pass terms (combine, old pair,
uses, rows, frames, the extension from `C` to `2C` records). Those are constant in the first
pass. Then `Inv.run_cont` with `K := G` prices the first pass against `Φ`, with no new event
proofs.

## Descent design (frames 823..6, cost only)

The value correspondence of SignLogHT3HeapReturn2752 is not needed for the price. Its abstract
side lives in the excluded module family. The pricing invariant `BInv n` holds at the seek of
frame `n+1` in mode one:

* frames `k ≤ n+1` keep the first-pass `Heap` facts: list `c k`, STEP and CUR;
* frames `k > n+1` are done: COMPLETE `= START + 32 dₖ`, END `= START + 32 eₖ` with
  `eₖ ≤ 2Cₖ`, and the output list `OUT..USED` holds `uₖ ≤ Cₖ` pointers into the complete
  prefix;
* Shape, the registers (x3, x6, x28, ports) and memory outside the widened footprint
  (frames, `[A, A + 72C)`, packet) are preserved.

Per frame `j = n+1`:

1. Mode-one lazy completion at seek: the batch draws (`TopSeekRows.batch_draw`, `range`,
   `partners`) and the insertions (pair in mode one returns to seek). These are the first-pass
   events with the draw step replaced; they are priced by the same `stepLeft` and `recLeft`
   terms of `mu`, with no new potential.
2. At full (`loc 300`): for a join, `HT3LoopFull2752.full` and `Batch.amortized_exact`. The
   price is `steps ≤ setup + 8·m·n + (7r+16)·|ys| + insertionCost r blocks + 10`, with
   `m, n ≤ Dⱼ`, `|ys| ≤ Cⱼ` and `r + blocks ≤ 2Cⱼ`. This is charged to the combine square
   `9Dⱼ²`, the old-pair term `8Cⱼ²`, the twin term and 1500 per frame. For a tip,
   `TopBatchTips2752.finish_tip`, exact in `n ≤ 5`.
3. The filter exit (`Filtered`) decrements x4 to frame `j−1`, keeps mode one and returns to
   seek. That re-establishes `BInv (n−1)`, with frame `j` now done.

Handoff: `BInv 4` at the seek of frame 5 is the worker 9 interface. My account delivers
`FixedSegment treeState → BInv 4` within `90,000,000 + Φ₀ − PhiLo` cycles and
`380,724 + 2C − BLo` blocks.

New modules for the descent (after `Phi`):

| module | content |
|---|---|
| `SignLogHT3BatchInv2752` | `BInv`, the widened footprint, entry from `ExitR` (restart or seek-full) |
| `SignLogHT3BatchSeek2752` | the mode-one events at seek (batch draw, saved cursor, insertion), against `mu` |
| `SignLogHT3BatchFrame2752` | `Loop.Input` from `BInv` at full; `Batch` → `BInv (n−1)` with the amortized price |
| `SignLogHT3BatchTip2752` | the tip frames 823..412 through `finish_tip` |
| `SignLogHT3BatchDown2752` | induction on `n` from 822 down to 4 |

Cheapest falsifying checks, in order:

1. `Layout` needs `d + 4·cap ≤ 2^24` and the children's outputs above `d + 4·cap`. Check
   against the installer's widths (`72C` from `0xc0000`, last at `0x4d7210 < 2^24`).
2. `Input.parentEq` and `modulus` hold at every frame from Shape.
3. `insertionCost r blocks` at `r = Cⱼ`, `blocks = Cⱼ` is below `16Cⱼ² + 850Cⱼ`.
