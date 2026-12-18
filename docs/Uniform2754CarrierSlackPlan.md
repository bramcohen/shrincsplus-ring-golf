# CarrierPriceSlack: decomposition plan (read-only analysis)

T = `uniform2754/hybrid-work/leader/record2756/trade2755` in worktree `d1start`
(branch `ClydeWallace22/uniform2754-d1high`, HEAD c8216c995). File:line references are relative to T.
Counts come from parsing `Uniform2754CarrierSlackTable.lean` and `Uniform2754CarrierStopCells.csv`
(the 30,186 cells line up row by row and cell by cell).

## 0. What is being decomposed

`CarrierPriceSlack` (Uniform2754CarrierSlackLink.lean:97) has two fields:
- `atB`: cells with `s = j` use the ordered branch.
- `offB`: every other cell uses `CarrierBranch` (`:86`, `tk' ≤ ordered ∧ price k q j s ≤ 11/10·z`)
  or `OrderedBranch` (`:90`, `ordered ≤ tk' ∧ piece k q j m · scale ≤ ordered`).

`atB` is empty: the table checks `c.s != c.j` for every cell (SlackTable `cellOk`, :64-68), and the
CSV `atB` column is 0 on all 30,186 rows. `cell_le` (`:150`) only uses `piece·scale ≤ booked'`, where
`booked' = min(ordered, tk')`.

## 1. Branch counts

There are two "via" columns, and they differ on 14 cells.

| | carrier (`tk < ordered`) | ordered (`ordered < tk`) | tie (`=`) |
|---|---|---|---|
| CSV `via` (old `tk`, no slack) | 24,221 | 5,716 | 249 |
| Slack table (`tk' = 1+⌈11/10·zSingle·scale⌉`), which is what `CarrierPriceSlack` sees | **24,211** | **5,730** | **245** |

Moving to slack shifts 9 old `tk` cells and 5 old ties to ordered, and 1 old `tk` cell to a tie.
Either branch closes a tie: both side conditions hold, so the cell needs only one of
`price ≤ 11/10·z` and `piece·scale ≤ ordered`.

Breakdown under the slack table:
- **Carrier, 24,211 cells.**
  - `ordered` is absent (10^50) on 24,114 of them: `t < 4`, `m > 8`, or `q > 53`
    (StopCells.py:43). Those cells have no ordered fallback.
  - 2,928 have `z = 0`, so `tk' = 1` and the cell needs `price ≤ 0`. They are all at j ≤ 4, all have
    `ordered` absent, and they occur in every one of the 129 rows.
  - 213 are guard-contact `G` cells (`s = 99`, j = 23..25, 11,025,743 ticks). These cannot use
    `PinDates`, which requires `s ≤ 36` (HighLoadCarrierPinClose.lean:66-70).
  - 3,483 are at j = 0..2 (`inPinRange = 0`, t = 1..3), the separate row.
  - Total: 159,316,237 ticks (29.6%).
- **Ordered, 5,730 cells.** All have j in 3..25, a finite `ordered`, `z > 0` and sKind `b`.
  Total: 378,670,532 ticks (**70.4%** of 537,987,411). `ordered` ranges from 2 to about 4.6e4 at the
  90th percentile, and 80 cells are at or above 10^6.
- **Tie, 245 cells.** 172 have `z = 0` with `ordered = tk' = 1`, so the ordered branch only needs
  `piece·scale ≤ 1`. Total: 642 ticks.
- All 30,186 cells have j ≤ 25 (start region). First lines in SlackTable: carrier :79, tie :106,
  ordered :117.

## 2. Ordered branch: is there an existing Lean certificate? No.

- `grep -ln "ordered\|Ordered\|plain"` matches 1,485 Lean files in T, but none of them bounds
  `Forest.Physical.piece k n j m` by a per-cell `ordered/scale` in the start region.
  - The `ChainOrderedProof*` files (444 files) and `ChainLateProof*` are **late-region** results:
    `Late.ordered (j : Fin 44) (m)` (ChainLateProofSplit.lean:13) splits `cell j k i` for the late
    dates, and `projectedZero`/`reduced` assume `32 ≤ j` (ChainLateProofZero.lean). Every slack
    cell has j ≤ 25.
  - No `*OrderedSound*` file exists. The `*Plain*.lean` files (ChainRepairPlain.lean: `Coins.normal`
    / `normalCeiling`, the ChainService*Plain files, and so on) are unrelated ceilings.
  - `HighLoadStart.startOfPiece` (HighLoadStart.lean:11) only consumes per-class bounds
    `piece ≤ p`; it does not produce them.
- The `ordered` numbers come from float/C++ packers: `pack_high`/`pack_join` driven by
  `Uniform2754ChainRepairPhysicalPlain.py:18-32`, read by Bulk.py through
  `Uniform2754CarrierStopCells.py:14-16,43`. CarrierLink.lean's own header lists item 2,
  "plain/ordered packing certificate per cell (not yet cited cell by cell)", as open.
- **Natural Lean route.** `tested` accepts its left disjunct `matrix ≤ q` (ChainRepairPhysicalBill.lean:37),
  and `matrixLe` (`:25`) gives `piece ≤ matrix`. `matrix` (`:18`) is closed form:
  `unitCap k · avg_y Σ_{g ∈ choices (span j) n m} roleQuote k y j n hi g` (m < 8 or j ≥ 35), or
  `lastNames`/`nameFee` (m = 8). It is 0 when `m = 0 ∧ 1 < floor k j` (`noTriple`, ChainRepairPhysicalClasses.lean:43).
  The ordered branch can therefore be discharged by `matrix k q j m · scale ≤ ordered`, which needs
  no W. This is new work: a generator that evaluates `roleQuote` sums per (k, n, j, m) as rationals,
  plus a kernel check. The first step is to confirm offline that the packer's `ordered` dominates
  `matrix·scale`. If the packer prices something stronger than `roleQuote`, the certificate has to
  follow the packer's route instead.
- Alternative: replace `OrderedBranch` by a weaker hypothesis, `piece·scale ≤ ordered` from **any**
  bound on `piece` (matrix or otherwise). `cell_le` needs nothing more.

## 3. Carrier branch: what can be evaluated now, and what needs W

The real price (CarrierLink.lean:48; HighLoadCarrierPinClose.lean:291-303) is

    price k n j s = CarrierBridge.price k n n (fun _ => n·64^(n+1)) rate
                  = unitCap k · (Σ_{i : PinIndex n j} rate i · |DrawRanks n| · |Tape| · n·64^(n+1)) / |Ticket| / |Bucket n|
    rate i        = rateOf' … (pinHot i) s T
                  = avg_t Σ_{a ∈ startSet (pinHot i)} starter(rolePool, siteAccount(markerPrice j s …)) s a · scale(census a) · T s (census a)
    T             = CarrierRolled.rolled (fun d => (binTable n (W d)).step d)

(`CarrierBridge.price` is in Uniform2753CarrierBridge.lean, which is not in this worktree; its text
is at commit 2df4ccfab.)

**Closed form now, independent of W:**
- `unitCap k` and the card factors. `owner_card`/`price_cancel` (HighLoadCarrierFits.lean:1170,1186)
  reduce `|Ticket|·|Bucket n|` to `64^(n+1)·(2^46·255^15)^(n+1)`.
- The index set `PinIndex n j` and `pinHot`.
- `starter`, a product of `reserve` = `price`/`settle` of `siteAccount` fees from `markerPrice j s`.
  It is nonnegative by Part A (`CarrierStarterNN.starterNN`).
- `Colors.scale (census a)` and the terminal table `endTable` (`endTariff/b!`, HighLoadCarrierRolled.lean:29-37).

**Needs W:** only `T s = rolled … s`, the backward roll over `datesFrom s` with menu masses
`max (W d p σ) 0`. This table depends on (n, s, W) only. It does not depend on j, m, k or u, so
there are at most 45 × 6 tables (one per n and per s ∈ {16, …, 36}), not one per cell.

### Blocking structural issue: `price` does not depend on m, but `z` does

`PinInterface.price : Fin 3 → ℕ → ℕ → ℕ → ℚ` takes (k, n, j, s) and no class (CarrierLink.lean:84,90),
and the real price expression above contains no `m`. `CarrierBranch` compares it with the
**per-class** `zSingle(m)`. Within one (u, q, j, s) group the float charge falls by orders of magnitude
across m. In 3,900 of the 5,471 carrier (u, q, j, s) groups, z takes more than one value. Among the
3,843 groups with at least two distinct positive z, the median max/min ratio is about 430 and the
largest is about 2·10^8. Example: CSV lines 25544-25552, u=64, q=54, j=4, s=28, `ordered` absent:
z falls from 1.23e-18 at m=0 to 6.2e-27 at m=8.

Because `carrier_price_pin_index` proves `piece k n j m ≤ price` for **every** m, one price must
cover the largest class. Booking each cell at its group's largest z (all classes) gives
6.5·10^13 ticks; at its largest z over m ≥ 1 it gives 3.0·10^12 ticks. The budget is 5.38·10^8.
**As stated, the carrier branch cannot be met by the current m-free price for most cells.**
Exact float-level ties within a group are the only exception.

Required fix, before any W work: make the carrier price class-aware.
- Option 1: restrict the encoding index to class-m wins. The `J` of `transfer'` becomes the
  `PinIndex` entries compatible with class m (role count or marker count = m). `PinPools`
  already takes `m` (`pinPools_index k m h35`, HighLoadCarrierPinClose.lean:284).
- Option 2: carry m into the rolled table's terminal tariff or the marker count.

Then `PinInterface.price` becomes `Fin 3 → ℕ → ℕ → ℕ → Fin 9 → ℚ`, and `CarrierBranch`/`PinConclusion`
take `c.m`. The changes to SlackLink are mechanical. Before writing any Lean, check offline that the
float `zSingle(m)` really is the class-m restriction of the same charge.

### Other carrier-side gaps
- **`z = 0` cells (2,928 carrier cells plus 172 ties).** They need `price ≤ 0`, but the price is ≥ 0
  (starter ≥ 0, `good` tables). So the price would have to be exactly 0 (empty class-m index), or the
  cell has to be routed through `piece ≤ 0`. Suggestion: add a third branch, `piece ≤ 0` (for
  example by `noTriple`, or by empty `wins`), which gives `piece·scale ≤ 0 ≤ booked'`.
- **G cells (213) and j = 0..2 cells (3,483).** These are outside `PinDates`/`inPinRange`. They need
  the guard fallback (CarrierGuardCells/GuardContact) and the separate-row argument. Neither goes
  through `carrier_price_pin_index`.

## 4. Closed-form bound on the price (the lead's preference)

Yes, once the price is class-aware:
1. **Monotone in W.** `roll` is monotone (`carrierMono`, CarrierBlockFold.lean:47) and linear in the
   menu masses (`carrierThinning`, `:53`). Any pointwise cap `W d p σ ≤ Ŵ(n, d, p, σ)` gives
   `T s ≤ T̂ s`. Pick Ŵ from a crude count, for example (number of strips of shape σ) × (largest
   `massOf`). Then a single BinBound proof per (n, d) replaces the per-cell W.
2. **Super-solution instead of an exact roll.** With Part A, `paidOneOfReach'`/`paidOfReach'` need
   only `Reach (carrierK L) (datesFrom s).reverse Seed Top`, where Top is any vector dominating the
   fold. A constant table `Top_n` with `roll (L d) Top_n ≤ Top_n` for all d (a supersolution), plus a
   `pay` check at 36, bounds the rate at every s by
   `Σ_a starter·scale·Top_n(census a)`, with one table per n.
   Checking this is one `decide +kernel`/`norm_num` sweep per n over censuses up to n.
3. **Price bound.** The price is then at most
   `unitCap k · n · |DrawRanks n|·|Tape| / (2^46·255^15)^(n+1) · Σ_{i ∈ PinIndex_m n j} avg_t Σ_a starter·scale·Top_n`.
   Every factor is closed form. Comparing with `11/10·zSingle` costs one rational inequality per
   (u, q, j, s, m) cell, or per (u, q, j, s) group if the class restriction factors out as a
   multiplier.
4. **Cost of looseness.** Carrier cells are only 29.6% of the booked ticks, and `booked' = min(ordered, tk')`.
   So for the 97 carrier cells with a finite `ordered`, a looser carrier bound can fall back to the
   ordered branch. The other 24,114 carrier cells have no ordered fallback, so a looser price must
   stay under 11/10·z or the budget changes. Measure the loss on the float side, from the ratio of
   the closed-form T̂ to the float z, before committing to the closed form.

## 5. Suggested order of work
1. (Offline) Confirm that `zSingle(m)` is the class-m restriction. Define the class-aware price and
   restate `PinInterface.price` with an m argument. Re-run `hypotheses_satisfiable`.
2. Add the `piece ≤ 0` branch for the z = 0 cells. Prove it by `noTriple`/empty `wins` where it
   applies, and list the cells where it does not.
3. Ordered branch (5,730 cells plus ties, 70% of ticks): generate the `matrix·scale ≤ ordered`
   certificate, or a packer-faithful certificate. W-free; can start now.
4. Carrier branch: choose Ŵ or a supersolution `Top_n` per n, prove BinBound/Reach once per n, then
   run a per-group rational check against 11/10·zSingle. W only enters through Ŵ.
5. G and j < 3 cells: guard fallback and the separate row, outside PinDates.
