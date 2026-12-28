# Area sides of the incomplete line by blocks of starts

**Target.** Checklist item 2.1.5, the incomplete line (D1). This note covers its area lengths
(L > 8), the `bill` hypothesis of `areaGenerated` in
[AreaGenerated](../../src/Uniform2754IncompleteAreaGenerated.lean). Both the 2,753 line and the
2,752 candidate keep this line.

**Status.** Paper argument plus numerical checks, nothing more. The block lemma is checked on
random cases. The μG figures come from the area model of the D1 forecast, a double-precision C++
program. No Lean exists yet beyond the two modules on main that §2 cites.

**Decision (28 Dec).** Use node 8, cap the lanes at m = 0, and take blocks of D = 8. The cost is
+9.25 μG on the incomplete line, against the 114 μG spare of the strict 2,752 budget. In return the
kernel work drops from ~10 thread-h (per-stop windows) to about 1 thread-h.

## 1. What is bounded

For each area length L, `unitTotal` is a sum over starts y of leftBill(y) · rightBill(y). Each bill
is a path sum whose spot fee grows with the area bonus. The bonus of a spot depends on where the
spot sits relative to the area slots [y, y+L], and this tilt is what makes the area term small:
the model's factor e^{-5L}.

So any bound that drops y fails:

- Base 1, meaning no tilt, loses the factor e^{-5L}.
- A per-spot maximum over all y costs a factor of about 1e13 at the best tilt.

## 2. Three coarsenings and their price

The μG figures bound the increase of the incomplete line by the sum over rows of
tail × (worst ratio − 1). Here tail is the row's L > 8 area share
(`pack_join_incomp.csv`, 0.0598 μG in all). The worst
ratio is taken over every root r ≤ q and every length of the row. The exact side is the model's own
choice: the minimum over p of the chord over the nodes e = 4, 6, 8, times premium(p, 0) from the
row's moments (`stage_moments.csv`). Both are generated files, not in git; [data/README.md](../../data/README.md#incomplete-area-blocks) lists them with their hashes. Every rate row
is non-negative, so the ratio bounds every dot product the row takes.

1. **Node 8.** [AreaLabelCap](../../src/Uniform2754IncompleteAreaLabelCap.lean) proves that
   labelPrice at the terminal grid is at most 2^j − 1 for r ≠ 1. That is the model's node e = 8 for
   every root. [AreaNodeFee](../../src/Uniform2754IncompleteAreaNodeFee.lean) (`capIE`) turns this
   into one coefficient table per side, valid at every required root. One lane at x = 0.2 serves
   r ≥ 2 and one at x ≈ 0 serves r = 0, with p = 5/1000. **Cost: +3.20 μG.** Serving r = 0 from the
   x = 0.2 lane as well would cost +138 μG.
2. **m capped at 0.** Rows with first generation m ≥ 1 carry tails of 5.7e-4, 3e-6 and 3e-12 μG,
   so pricing them with the m = 0 lane costs little. **Cost: +4.82 μG in all.** The lanes drop from
   336 to 56: 28 lengths times 2 x values.
3. **Blocks of starts.** This is the lemma below, with D = 8. **Cost: +9.25 μG in all.** D = 4
   would cost +4.81 μG and D = 16 +36.4 μG. These figures already take in the sides as Lean has
   them: gap L − 1 on the left and gap L on the right (`areaGenerated`), against the booking's gap
   L on both. They also use r = 0 at x = 0 exactly, and a last block clipped to length
   L + y1 − y0 (§3). With the booking's gaps on both sides the cost was +14.86 μG.

## 3. The block lemma

**Lemma** (`areaBlock` in [AreaBlock](../../src/Uniform2754IncompleteAreaBlock.lean)). Let
y0 ≤ y and y + L ≤ y0 + L', and let E ≤ I hold entrywise. Then for every spot u,

  areaUnits L h y u I E ≤ areaUnits L' h y0 u I E.

For a block [y0, y1], with y1 = min(y0 + D − 1, 2048 − L), take L' = L + y1 − y0. So only the
last block is clipped.

**Proof.** Layer i counts the slots a in [0, L·2^i] with residueCount (11+i−j) (a − start). The end
slots a = 0 and a = L·2^i carry weight E and the inner slots weight I. The start is
(2x−1)·2^(10−j+i) − 2^i·y − 1024, so the count depends on a + 2^i·y alone. Write X = a + 2^i·y.

The slots of (L, y) are X in [2^i·y, 2^i·(y+L)]. Since y0 ≤ y and y + L ≤ y0 + L + D − 1, these lie
inside the slots [2^i·y0, 2^i·(y0+L+D−1)] of (L+D−1, y0). Compare weights slot by slot:

- An inner slot of (L, y) is an inner slot of the larger area.
- An end slot of (L, y) is an inner or an end slot of the larger area, so its weight E is at most
  the larger area's weight there.

Every count is non-negative, so the sum over the smaller set is at most the sum over the larger
one. ∎

E ≤ I is not a consequence of `capIE`. It is a property of the tables: the generator takes
I = ⌈capFee(mult 2)·Q/2^(11+i−j)⌉ and E = ⌈capFee(mult 1)·Q/2^(11+i−j)⌉ with the same
denominator, and `capFee` grows with mult because the base is at least 1. The kernel checks E ≤ I
on each lane's 11 × h table, which is cheap.

The block lemma gives no monotonicity by itself. Two facts complete it:

- `areaFee` is monotone in its units, since it is a ceiling of a product with non-negative factors;
- by `areaPrices` at y, the rate at every start y of the block is priced by
  areaFee (L', y0) ≥ areaFee (L, y).

So the side at every y of a block is at most the side with one fee, f_{y0, L'}, and that fee is
shared by the whole block. `replayRaise` in
[AreaForward](../../src/Uniform2754IncompleteAreaForward.lean) lets the bill take the larger
prices.

[AreaBlocksLemma.py](scripts/AreaBlocksLemma.py) checks the lemma on 93,932 random cases, using
exactly the counts above.

The figures of §2 come from [AreaBlocksCost.py](scripts/AreaBlocksCost.py). It compiles and runs
[AreaBlocksModel.cpp](scripts/AreaBlocksModel.cpp). That file is the D1 area model
`forced_tilt.cpp` with two additions: the sides at gaps L − 1 and L, and the block pass. Its
exact column, gap L on both sides, is the booked one and is unchanged.

The table gives the worst ratio, over L = 9…36 at node 8 and m = 0, of the block sum (gaps L − 1
and L) to the booked exact sum:

| D | x = 0.2 | x = 0 |
|---:|---:|---:|
| 1 | 0.93 | 0.93 |
| 4 | 1.69 | 1.29 |
| 8 | 4.01 | 2.16 |
| 16 | 20.8 | 5.33 |

At D = 1 the exact sum with the Lean gaps is 0.56-0.93 of the booked one.

## 4. Why blocks cut the work

One fee per block helps only if one pass yields the sides at every start of the block. Today's
`SideEval.evaluate` runs from each stop down to 0, one stop per vector digit. A per-stop window
then costs about 0.33 s per (lane, y) at 8 GB, which comes to ~10 thread-h for 56 lanes. That was
measured: a window at 2048 endpoints with 116 digits is killed at 9.8 GB.

A forward pass from 0 upward reads the path sum to every y in turn, and the spot fees do not
depend on direction. `leftForward` in [AreaForward](../../src/Uniform2754IncompleteAreaForward.lean)
proves this for `sideReplay`: the side with stop y ≤ Y is the forward sum from (0, −1) on the band
side Y, read at position y. Both bills of `areaGenerated` are sides of this kind once
`mirroredReplay` has turned the right one: gap L − 1 at stop y, and gap L at stop 2048 − y − L. Vectorised over (lane, side, block) digits, D = 8 gives:

- 56 · 2 · 256 = 28,672 digits;
- ~150-240 forward sweeps of ~20 s, so ~1 thread-h at ≤ 8 GB;
- source below 1 MB, since each sweep emits one scalar per lane: the sum of left · right over its
  blocks.

## 5. Lean

Done:

1. The block lemma, `areaBlock`.
2. The transposition, `transpose`, `fwdStep` and `fwdLe` with `leftForward`. Any G ≥ 0 with
   origin + push G ≤ G on the states bounds the forward sums, and so the bills.

Since written:

3. `areaFee` monotone in its units, and the block form of `areaPrices`
   (`Uniform2754IncompleteAreaBlockPrices`).
4. The integer forward sweep (`Uniform2754IncompleteAreaForwardSweep`, light, kernel-checked by
   `decide +kernel`): `S` blocks packed as digits of one natural number, one sweep per (lane, side,
   block group). `sweepFwdOK` and `outEq` (`Uniform2754IncompleteAreaForwardSweepOK`) show that a
   passing sweep gives `FwdOK` for each digit's fee table, and that its outputs are the `fwdOut`
   values.
5. The analogue of `areaGenerated`: `areaSweepGenerated` (`Uniform2754IncompleteAreaForwardSide`).
   From passing left and right sweeps and a kernel-checked bill `billSum ≤ N`, it gives
   `unitTotal ≤ N / scale²`.
6. The D1 integration, `Stem.D1.areaWords` (`Uniform2754IncompleteD1AreaLanes`): caps from the
   lanes (`LaneCaps`, one `LaneFact` per (L, h, x) lane) and a dot product check at the caps
   (`capDot ≤ ad`) give `AreaWords`, the area half of `CellCheckHat.Sound`. The root r = 1 has no
   rate (`rateOne`), and m = 0 lanes serve every first generation (`unitAge`).

The generator is `generators/AreaForward/gen_all.py`. It reads a table of lanes
(L, h, base, x, price) and writes three modules per lane: left sweeps, right sweeps with the
bill, and the heavy `laneFact`. It also writes a sha256 manifest of what it generated. The
generated Lean stays out of git until the schedule table (base per L, x for r = 0 and r ≥ 2) is
fixed.

Still open: the schedule table itself, and the dot product check at the caps.

### Time

Measured with isobuild2 user time, at L = 32, S = 20, D = 16. One sweep over rows 0…1279 takes
11.1 s. Of that, the gather of earlier rows' reads takes 6.2 s (43 reads a row at about 110 µs
each) and the fee takes 4.2 s (0.9 s of it units). The cost is per row and per read, not per
digit: at S = 5, 10 and 20 the same sweep takes 9.4, 9.7 and 11.4 s. Every sweep must start at
row 0, because the recursion reaches back to start(e) − g and the units depend on the anchor at
every distance. So a side costs about 2048² / (2·S·D) rows at ~8.7 ms a row. One lane (both
sides) takes ~180 s at a peak of 8.3 GB, the same for D = 8 and D = 16. That makes ~2.8
thread-h for 56 lanes, plus ~3 min for each extra (L, h) lane. Memory, ~1.7 MB a row plus
0.1 MB per row and digit, holds S near 20.

Two local changes would cut about 25% (to ~2.2 thread-h): a Horner-form gather, and masks
cached per n in the digit sums. Each needs a re-proof in `Uniform2754IncompleteAreaForwardSweepOK`.
They wait until the lanes pass. A larger D cuts time as 1/D but costs μG (§2: D = 16 is
+36.4 μG against +9.25 at D = 8).
