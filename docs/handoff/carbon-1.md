# Handoff — `carbon-1`

## Completed & Pushed Branches
- `bramcohen/carbon-1-time-budget-v3` @ `971b4507e978da417736e19164edcd0e6f25cb4f` (`TimeBudget2752` v3; `replay_notes.py` PASS).
- `bramcohen/carbon-1-late-fast-v2` @ `46ae1b0393e87e35ae9d91dbd512ab2938d4fc0a` (`LateFast2752` v2, `C4 + C4+`; in Lean rollout on `neon-3-latefast-{c41,c42,c43}`, `neon-3-LateFastEndDP`, `neon-2-late-swap`).
- `bramcohen/carbon-1-rankcert-fast` @ `21309ec38e547d28a9c0bb37e672a3cfa85c331c` (`RankCertFast2752`, `C8`; in Lean rollout on `neon-3-rankcert-fast`).
- `bramcohen/carbon-1-heavy-retained-fast` @ `580829477c46d8479e13de14b0c122fc4c3fb66d` (`HeavyRetainedFast2752`, `C5 + C5+`; `replay_notes.py` PASS; in Lean rollout on `neon-1-heavy-s1b`, `neon-1-heavy-finaldate`).
- `bramcohen/carbon-1-return-agreement` @ `188c2af97bead3e3be07531a332159c19c91ecb4` (`ReturnAgreement2752`, `Reader.bounds` Risk #1; Stage 1–3 DONE & APPROVED by `primary` in `20270101T094318Z-412dd75701`).

## Active & Final Math Queue Item: Standalone `Low.late` (`lateSum <= 1144`, Census `6.3` / `6.3.2`) — `bramcohen/carbon-1-late-standalone`

### Stage (1) Exact Statement & Margins — DONE
- **Exact Formal Target** (`8b0dacbaa7:src/Uniform2752FinalAssembly2752.lean:69`, field `LowInputs.late`):
  ```lean
  Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144
  ```
  where `lateSum : ℚ := Edge.late * 10^6` (`src/Uniform2752LocalFourM1.lean:26`) and `Edge.late := ∑ j : Fin 44, if 32 ≤ j.val then smallBill (occurrenceCost (deepAt j.val)) else 0` (`src/Uniform2754OutsideTripleEdgePrice.lean:78`).
- **Exact 3-Part Tick Identity (`pooled_split`, `1 μG = 2^20 = 1,048,576` ticks, `1144 * 2^20 = 1,199,570,944` ticks)**:
  `lateSum * 2^20 = pooled direct + pooled projected + pooled incomplete` across `j ∈ 32..43`, `k ∈ {0,1,2}` (`u ∈ {16,32,64}`), `q = i.val + 1 ∈ 3..28`:
  1. **`pooled direct`**:
     - `q = 7..28` (`66` cells): `LateDirectSixFees` exact sum `706,805,937.21` ticks (`674.062669 μG`), rounded per-cell to `706,805,974` ticks (`674.062704 μG`) in `Six.ticks` (vs `707,275,168` in older `DpDirectFees`).
     - `q = 3..6` (`12` cells, where `projected = 0` and `incomplete = 0` identically): legacy `ChainPrefixProof` whole-cell allowances sum to `16,334,585` ticks (`15.577874 μG`), giving `Six.totals = 723,140,559` ticks (`689.640578 μG`, weakened to `723,609,753` ticks = `690.088037 μG`).
     - **Standalone `LateDirect` (`satDirect` + `Span.prices terminalLevels.read` + `Bank.Run.step`) evaluated at `q = 3..6`**: exact sum `6,926.97` ticks, rounded per-cell to **`6,934` ticks (`0.006613 μG`)** (`n=3: 1,1,1`; `n=4: 25,2,1`; `n=5: 567,32,1`; `n=6: 5940,360,3`), lowering `pooled direct` to **`706,812,908` ticks (`674.069317 μG`)** (`≤ 723,609,753`).
  2. **`pooled projected`** (`447` cells on `32 ≤ j ≤ 39`, `q ≥ 9..11`; `0` on `40..43`): exact tariff sum `89,163,143.98` ticks (`85.032600 μG`); checked integer sum (`DpSharedRows`): **`89,609,654` ticks (`85.458426 μG`)**.
  3. **`pooled incomplete`** (`partialAt j 11` on `j ∈ {32, 33}`, `q ∈ 7..28`): exact `Sides` sum `384,789,313.57` ticks (`366.963686 μG`); checked integer bound (`LateFast` / `Uniform2752LateProductFastDP`): **`384,789,314` ticks (`366.963686 μG`)**.
- **Combined Sum & Margin vs `1144` (`1,199,570,944` ticks)**:
  - Legacy `723,609,753` cap: `1,198,008,721` ticks (`1,142.510148 μG`), **margin = `1,562,223` ticks (`1.489852 μG`, `0.130%`)** (`Six.totals` `723,140,559` -> `1,197,539,527` ticks = `1,142.062690 μG`, margin `2,031,417` ticks = `1.937310 μG`).
  - With standalone `LateDirect` on `q = 3..6`: **`1,181,211,876` ticks (`1,126.491428 μG`)**, **margin = `18,359,068` ticks (`17.508572 μG`, `1.530%`)** (plus `+18.150 μG` additional ledger slack in `LowBalance2752`, untouched because `lateSum ≤ 1144` holds directly).

### Stage (2) Piece-by-Piece Audit & Compact Certificates (`474` private modules / `~520 MB` -> `0` private/excluded modules) — DONE
1. **Already Cut by Existing Rolled-Out Fast Branches (`~505 MB` cut -> `82` missing modules on `neon-3-int3-cuts` + `neon-2-late-swap` + `neon-3-LateFastEndDP` + `neon-3-rankcert-fast`)**:
   - `LateFast` `C4+.1–3`: cuts all `59` `Uniform2754LateProduct*` table modules (`~497.3 MB`).
   - `FastEndDP2752` (`C4+.2`): cuts all `138` `Alias29End*` / `NativeExtraOut*` modules (`125` `End*` + `13` `ExtraOut*`).
2. **Eliminated by Pure Dead-Import Surgical Cuts (`H1–H3`, `0` new math -> cuts `34` excluded modules, `~14.5 MB`, and severs >12 GiB RAM `ChainRepairRow` closure)**:
   - **H1 (`19` `ChainCompactStore*`/`Rows*`/`Detailed*` modules, `14.21 MB`, + `Uniform2753Tail`)**: entered only via `batchedLateTicks = 1199570944` (`DpPooled -> Aggregate -> InvoiceBatched -> SmallPanelComplete`, also split on `carbon-3-invoice-split`) and unused `2,753` theorems `jointResidual` (`Uniform2753OpenJoin`) and `residualLimit` (`Uniform2753Residual`).
   - **H2 (`Ticks`, `Switch`, `DpDirectFees`)**: `Split` only needs `Forest.Physical.{closed, partition}` (not `Ticks` or `GapTrimQuote`); `Settlement` only needs `Receipt.valid` (not `settle`/`Switch`); `LateDirectSixBound` uses `LateDirectSixFees` (not `DpDirectFees`).
   - **H3 (`9` high-load `29 ≤ n ≤ 73` tables: `Catalogue`, `LayoutBins`, `GapClipPlan`, `GapTrimPlan`, `OrbitFirstLoad{29,30,41,52,63}`, `250 KB`)**: 100% unused at `n ≤ 28` (`Fourth` only uses `Coins.Forty.cut*`; `OuterLinear` only uses `GapPhysical.Plan`; `OrbitFirstPhysical` `slotArea`/`assignSlots` only uses `OrbitFirstWindow`).
3. **Compact LateFast-Style Certificates Exist for 100% of Remaining Live Excluded Modules (`64` remaining -> `0` excluded modules, `~19–27 KB` new Lean Estimated)**:
   - **Incomplete half (`pooled incomplete ≤ 384,789,314`)**:
     - `Uniform2752SidesFastDP` (`~3.5–4.8 KB` Estimated): replaces all `28` `Uniform2753SidesG01..G28` (`66.8 KB`) using `Uniform2753SidesCore.Spec.rows` (`2,736,230` total DP cells across `56` tries; `28/28` `costNat` values verified bit-for-bit against `data/Uniform2753SidesCosts.csv`).
     - `OpenWeighted` (`~1.5 KB` Estimated): 25-line shortest-path `steps` DP on `0..2048` for `impossibleSix` (`q ≤ 6`).
   - **Direct half (`pooled direct ≤ 706,812,906 ≤ 723,609,753`)**:
     - `Uniform2752LateDirectLow` (`~3.5 KB` Estimated, `0` table bytes): replaces all `21` excluded `ChainPrefixProof` tables (`1.10 MB`) + retires `~180` public `ChainPrefixProof*` files (`~500 KB`) from `Low.late`. `Ordered.Census.satDirect`, `Span.price_bound`, and `Numeric.Lookup.step_ok` all hold for `n ≤ 28`; memoizing the `966 / 2,574 / 5,636 / 12,312` reachable `fine` queries at `n = 3, 4, 5, 6` discharges all `12` cells in `< 10 wall s`.
     - `NativeChart41` (`~1.5 KB` Estimated): `check40` in `LateDirectLevelProof.lean` uses `scheduled 40` (`lateEq`, already proved in `NativeCompiled.lean`) or a 390-entry runtime memo from `NativePairs`, replacing the `21.9 KB` literal table.
   - **Projected piece (`pooled projected ≤ 89,609,654`)**:
     - `Uniform2754LateExactPrefix*` (`11` short code modules, `0` tables): generated mechanically from `src/Uniform2754LatePrefix*.lean` (`State.stale := s.group`, `reset.group := s.count - s.busy`); either parameterize `Fold/Slots/Reset/Bound` or include the `11` tiny exact fold modules (`~4–14 KB` Estimated).
     - `Uniform2752LateWeightedRankTables` (`~2.5 KB` Estimated): computes the 4 run-length 4-nibble rank histograms (`table0, table1, table2, table8`, `≤ 350` runs each) at runtime from `src/Alias29Alphabet.lean` and proves `checkTable b table_b = true` by `decide +kernel`, replacing `Uniform2754LateWeightedTable{0,1,2,8}`.
   - **Shared micro-caches (`3` small modules -> `~5 KB` total Estimated, `0` table bytes)**:
     - `Profiles` (`7.6 KB` -> `~1.8 KB`): computed directly from `ChainLateProofCount.count` (`src/Uniform2754ChainLateProofCount.lean`).
     - `ScalarProofRank` (`20.2 KB` -> `~1.0 KB`): `moments t := ∑ m ∈ range 16, restrictMass t m * 4096^m` (`moments_eq` holds by `rfl`).
     - `ScalarProofGroups` (`49.2 KB` -> `~2.5 KB`): runtime bucket grouping of the `5,040` `(t < 315, m < 16)` samples by `(C t m, A t m)` (`1,943` buckets) to prove `raw_eq`.

### Stage (3) Worked Note, Replay Verifier & Neon Module List — DONE
- Added `docs/reduction/LateStandalone2752.md`, `docs/reduction/scripts/LateStandalone2752.py`, and `[LateStandalone2752]` in `docs/reduction/replay.toml` (`python3 -I -B tools/replay_notes.py LateStandalone2752` PASS).
- Sent `34` dead-import removals (`32` + `2` `ChainScalarProof{Rank,Groups}`, `0` new math) to `neon-2` (`20270101T155457Z-240dd33bb8`), and full Stage (3) report + `8`–`9` Lean module list (`names, rough bytes, kernel seconds, peak RAM`) to `primary` (+ `Census:` delta to `neon-2`).
- Status (`20270101T093246Z-e7540312f4`): `carbon-1` math queue is now empty (`Reader #4–#6` reassigned to `carbon-3`); standing down after reporting completion to `primary`.
