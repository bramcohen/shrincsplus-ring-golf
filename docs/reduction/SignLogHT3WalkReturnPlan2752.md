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

## Tip phase (done in Lean, 29 Dec)

`SignLogHT3BatchTip{Finish,Insert,Phase,Step,Run,Start}2752` and `SignLogHT3BatchDone2752`.
The invariant `Snap f` keeps the first-pass `Heap` against a snapshot that is taken again
after each finished tip. A finished tip keeps END at `START + 32·5`, so `Heap` still holds at
every frame. `Snap.tips` charges each remaining tip record its `recCost`, which comes out of
the residual `recLeft`. It also charges 90 static steps per tip (seek 4 plus
`finish_tip ≤ 21 + 13·5`), 37,080 in all. Each record costs one block.

## Join phase design (frames 411..5)

**Why the tip invariant does not carry over.** A finished join holds up to `2Cⱼ` records:
the lazy prefix plus the combine extension. Its END can therefore pass `START + 32·cap`, and
`Heap.finish`/`Heap.bound` fail at that frame. No choice of snapshot repairs this, because
`Heap.start` and `Heap.finish` both read the live state.

**Invariant `JSnap f`** (seek of frame `f`, mode one, `5 ≤ f ≤ 411`):

* `HeapUpTo f q s c st cur`. This is the `Heap` fields with `finish`, `bound`, `step` and
  `cursor` restricted to frames `j ≤ f`, plus `start` at every frame and `outside` against
  `Written q`.
* `Shape q`, the 72C footprint, OUT/STOP for all frames, and `fresh` (USED = OUT) for `j ≤ f`.
* `Done` for every `j > f`, as in `Snap`. A finished join also has
  `END ≤ START + 64·cap` and its records up to COMPLETE unchanged.
* `Records` restricted to `j ≤ f`, the ports, x6, the kept registers, and the link.

**Events at join `f` in mode one, before full.**

1. Seek: the join dispatches to the live branch (`range`) or to `batch_draw`. `batch_draw`
   either sends `done` to `loc 159` or goes on to `range`, then `partners`.
2. The draws read only the children's START and COMPLETE (`startAt`, `complete`) and records
   below COMPLETE. Both children are `Done`, so their reads are fixed.
3. On a hit the pair packet goes through HASH and the twin scan, then stores into list `f`.
   `TopTwins.target` then returns to seek, as in mode one. This is the first-pass
   `PairStore`/`MatchInsert` argument with `HeapUpTo` in place of `Heap`. Only frame `f` is
   written, and `f` is below every finished frame.
4. On exhaustion the draw advances: STEP goes up by one and CUR is cleared.

**Price of the events.** The residual `mu` pays for them as in the first pass. A draw at
STEP `x` pays `stepCost x`, out of `stepLeft (stepCap f) (st f)`, since STEP stays below
`total ≤ 2D_f = stepCap f`. An insertion at count `n` pays `recCost n`, out of `recLeft`.
Mode one adds `batch_draw` (10) and the range clipping (≤ 5) to each draw. That is at most
20 more than a mode-zero draw, so at most `20·2D = 1,191,400` in all. It is booked statically
against the slack: the account's cap is 1,052,065,617 and the paper total is 1,024.5M.

**At full (`loc 159` → combine `loc 300`).** `HT3.FixedBatch.batch` (worker 9,
`SignLogHT3FixedBatch2752`, not on main yet) gives a `FixedSegment` to `Loop.Batch` within
`Loop.budget`. `Batch.amortized_exact` then tightens the step count to
`setup + 8(n+1)m + (7r+16)|ys| + insertionCost r blocks + 10`, with `m, n ≤ D_f`,
`r, blocks ≤ C_f`. `Loop.Input` comes from `JSnap f`: the frame words, the children's OUT
and USED, and each child output pointer's span in its complete prefix. The filter exit
decrements to `f−1` and keeps mode one. `JSnap (f−1)` follows, with `f` now `Done`.

**Static per-frame charge.** `F_f = setup + 8(D_f+1)D_f + (7C_f+16)C_f + insertionCost C_f C_f
+ 10 + 500`, summed over `5..411`. (Corrected 30 Dec: this formula sums to 387.4M, not the
235.7M first written here. The bound actually used is `combinePrice`, 277.0M over `6..411`;
see "Frame-5 handoff and the closing budget".)

**Handoff.** `JSnap 5` (frame 5 in mode one, before its lazy completion) is translated into
worker 9's `Low.Handoff` (`pc = 0x5cb8` = `loc 159` …). Check first: worker 9's handoff is at
`loc 159` (full) of frame 5, not at the seek. If so, frame 5's lazy completion is mine, and the
induction stops at the seek-full of frame 5.

Cheapest falsifying checks for this phase, in order:

1. The mode-one draw reads no child END. Verified in `TopSeekRows` (`startAt`, `complete`,
   `limit` and `current` read START, COMPLETE, STEP and the x8/x9 frames only).
2. Pair stores at `f` write only frame `f`, the packet and list `f` below `START + 32·cap`
   (first-pass `store_mem`, needs only the frame-`f` fields).
3. Combine writes at most `C_f` records past COMPLETE: `Batch.blocks ≤ g.cap`.

## Frame-5 handoff and the closing budget (30 Dec)

**Cut.** `Snap.toFive` (SignLogHT3JoinRun2752) ends at `Five`: `JAt` at `loc 159` of frame 5 in
mode one, after frame 5's lazy completion and before its batch. This is worker 9's `Low.Handoff`
point (`pc = 0x5cb8`, `x4 = 0x92140`, `x7 ≠ 0`).

**Entry.** The walk starts from `HT3.Launch.First sk h r` (= `Loaded .sign h seed 0x1010 0x18d0 r`),
with 380,724 blocks spent before `r`. SignLogHT3Adapter2752 gives `Shape r modulus`, the first-pass
`Heap`, and the registers (`x4 = frame 256`, `x7 = 0`). `Loaded.common` and `Loaded.beforeStep` give
`Before.Initial r 0x1010`, and a heap `Frames.Heap 823 u v` whose reads agree with `r` on
`[0x92040, 0x96018)`.

**Translation.** Each field of `Handoff t z` is reduced to one word-preservation fact,
`read t q = read r q`, over the 40 addresses of `0x920f4 :: Before.fixed`, `Grandchild.extra`,
`FrameFive.extra` and `Resume.starts`, plus the current counts. These addresses are frame words at
offsets 0, 8, 12, 16, 20 and 48 (frames 1 to 11), and 52 and 56 (frames 2 to 5). The sources are:

| offset | source at `t` | source at `r` |
|---|---|---|
| 0 (START) | `HeapUpTo.start`, `JAt.start` | the same `listStart` |
| 8, 12, 16, 20 | `HeapUpTo.static` (t vs snapshot), `Shape` at the snapshot | `Shape r M` |
| 48 | `JMem.outW` | `Outs r` |
| 52, 56 (j ≤ 5) | `JMem.fresh` | `Outs r` |

The counts and lists come from these:
* `count2..5` from `HeapUpTo.finish` (`z.k, z.r, z.old4, z.old5` = `c 2..5`);
* `used6..11` and `rows6..11` from `Done.out` (`n_j = |ys|`, `Span` from `top`);
* `Resume.Lists` from `Done.complete` at frames 6 to 9;
* `PendingRead`/`Ready` STEP and CUR at frames 2, 3 and 4 from the new `JAt.low`
  (`STEP + [CUR ≠ 0] ≤ 2·cap(2j) = 2984` for j = 2 and 3) and `curOk`, which gives `Address`.

**Blocks.** Per join frame, `B + c f ≤ 2 cap f`: the lazy part fills to `cap f`, and the combine
adds at most `cap f`. So the walk's blocks after `r` are at most `β(c_start) + Σ_{6..411} cap`
= 59,570 + 40,160. Worker 9 adds `blocks z = Σ_{2..5}(2 cap − n)`. Every insertion is counted once
against `cap − c_start`. So `b + blocks z ≤ 380,724 + 59,570 + Σ_{2..411} cap = 497,804`, against
499,864 in `Fits`. Under worker 9's `launch_bind`, the walk from `r` has 228,327 blocks, and
`β + Σ_{6..411} cap + max blocks z = 59,570 + 40,160 + 34,700 = 134,430` fits with room. (An
earlier figure of 12,476 for `Σ_{6..411} cap` was a mis-sum. `joinBlocks_eq` proves 40,160.)

**Ordinary cost.** The second pass costs the residual `mu` plus a static
`S = 90·412 + Σ_{6..411}(combinePrice j + 25) + 25 = 277,094,241`. Here
`combinePrice f = 21 + 8(C₂f+1)C₂f + (7C_f+16)C_f + (14C_f+47)C_f + 17C_f`, from
`Batch.amortized`. Worker 9's `phi z` is antitone in the counts. At its worst (all counts 0) it is
3,145,764,721, which leaves `4,408,522,852 − phi − 190,000,000 = 1,072,758,131` for everything up
to the cut. The use is 31.2M (signer to `r`), plus `mu₀ ≤ 698,789,090`, plus `S`, about 1,007.1M,
which leaves about 65.6M. (The bound used here is `combinePrice`. The earlier `F_f` figure is corrected above.) This
`S + 28,763 = 277,123,004` is worker 9's `X`, and it meets their no-residual-credit criterion
`X ≤ 283,969,041`.
