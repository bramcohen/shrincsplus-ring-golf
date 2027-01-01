# Handoff — `neon-1`

Updated: 2027-01-01T09:34Z

## Completed & Pushed Branches
1. **`Low.joint` (`6.2.2.10`–`6.2.2.11`, M1–M3 & M9–M12)**:
   - Branch: `bramcohen/neon-1-joint-prefix` @ `d40fad05eddbecbe4365b8b5a6577b4e5732b040` (base `40a0e93077`).
   - Probes: `Uniform2752InteriorJointHistoryPrefix`, `Uniform2752InteriorJointProductProof`.
   - Coordinated with `opus-b1` via relay on M1/M3 `d` and `rank` interface.

2. **`Heavy.finalDate` (`3.4`, all 408 cells closed under `C5+.3`)**:
   - Branch: `bramcohen/neon-1-heavy-finaldate` @ `cf3a52a4684e20488ab007c3beff30f68da32692` (also cleanly merged into `bramcohen/neon-1-heavy-s1b`).
   - `HeavyFinalEval2752`, `HeavyFinalWeights2752`, `HeavyFinalSlabs0..2` (17 hoisted `decide +kernel` load slabs), `HeavyFinalDate2752` (`finalDate_closed` at exact `FinalAssembly2752.lean:46` type).
   - Probes: `HeavyFinalCell2_45_43`, `HeavyFinalDate2752`.

3. **`Heavy.firstRetained` (`3.2`) + `Heavy.middleRetained` (`3.3`) — ALL 51 cells closed under `C5+.1` + `C5+.2`**:
   - Branch: `bramcohen/neon-1-heavy-s1b` (merged cleanly with `bramcohen/neon-1-heavy-finaldate`).
   - `C5+.1a`: `Uniform2752RetainedFrontWalkFast.lean` (168-slot `Array Nat` `partialArr` + `partialArr_eq`, zero `safeRate`).
   - `C5+.1b`: `Uniform2752RetainedFrontUniversalMenus.lean`, `Uniform2752RetainedFrontUnivMenuShard0..2.lean`, `Uniform2752RetainedFrontUnivMenuAll.lean` (`85 → 3` `q`-independent shards).
   - `C5+.2`: `Uniform2752S1bCheckFast.lean` + `34` load-slab files (`Uniform2752S1bLoad29..45{Data,}.lean`) + `Uniform2752S1bAll.lean` (`firstRetained_closed` & `middleRetained_closed` at exact `FinalAssembly2752.lean:39,43` types).
   - Probes: `Uniform2752S1bQ30Ready`, `Uniform2752S1bAll`.

4. **`Heavy.sweepRetained` (`3.1`) — Stage 1 (`3.1.1` + `3.1.4`) & Stage 2 (`3.1.3`) pushed on `bramcohen/neon-1-heavy-s1b` @ `6994f727214ff46fd10f9249beafe1ee12c38731`**:
   - Imported `PriceEightReady2752.lean` (`ded660b1d0`), `Sweep{16,32,64}Ready2752.lean` (`26d0541b08`, `862dae3998`, `1f150fe527`), and the 11 `w2-heavy-retained` sweep bridge modules (`Uniform2752LargeSweep{Gate,Crossing,Products,Limits,Support,Index,Rank,Entries,Refined,Profile,ProfileCap}.lean`).
   - Added `src/Uniform2752SweepDirected.lean` + `generators/sweep_directed_2752.py` + `src/Uniform2752SweepDirected{16,32,64}.lean` (`215 KB`, `252 KB`, `261 KB`):
     - Reuses `S1b.selectBoxK` (`LawBox`, 0 new rank tables!) and `Packed.terminal` (0 new guard tables!) with 88-bit `rho` (matching `FirstCover.Tariff.price` directly) and a pure-`ℕ` `2^200` backward DP.
     - Verified in Python across all 78 rows (`worst relative gap = 3.21e-8` at `(32, 47)`).
     - Exposes `sweep_of_directed_check` reducing `3.1` to the `3.1.2` physical sweep cap for `sweepSchedule k (paramsOf (rowParams (q - 46)))`.
   - Probes: `Uniform2752SweepDirected`, `Uniform2752SweepDirected16`, `Uniform2752SweepDirected32`, `Uniform2752SweepDirected64`.

## Next Steps (In Progress on `bramcohen/neon-1-heavy-s1b`)
1. **Fix any VM build failures FIRST** on `heavy-s1b` (`S1bAll`, `SweepDirected{,16,32,64}`), `heavy-finaldate`, or `joint-prefix` as soon as `primary` reports them.
2. **Stage 3 (`3.1.2` physical sweep cap)** — close `cap` of `sweep_of_directed_check` in 3 clean pieces:
   - `Uniform2752SweepTransport.lean`: wire `profile_cap` + `UnionLaw.price_from_positions` + `FirstCover.Tariff.named_pool` (with `c = Change.normal`, `labels = fun _ => none`, `p.front 0 = 2^224`) + `Rank.direct_eq` / `Rank.bill_le` / `Nat.descFactorial_le_pow` → donor `budget` obligation.
   - `Uniform2752SweepDonor.lean`: discharge donor `budget` using `Uniform2752LargeSweepEvent.event_price`, `Uniform2752LargeSweepActive.active_acquire`, `Uniform2752LargeSweepCover.Markers.cover`, `Uniform2752LargeSweepOuter.physical_incoming`, `Uniform2752LargeFirstTipPrice.tip_rounded`, `Uniform2752LargeSweepProcess`, and depth-8 open-cell demand `c_t` (`DeepSweep`).
   - `Uniform2752SweepDonorCert{16,32,64}.lean`: `decide +kernel` certificates verifying the `selection`, `transfer`, and late-forest inequalities for all 78×8 `(k, q, e)`.
3. **Stage 4 (`src/Uniform2752HeavyInputs2752.lean`)**:
   - Assemble all 4 `LargePort.HeavyInputs` fields (`sweepRetained`, `firstRetained`, `middleRetained`, `finalDate`) at exact `Uniform2752FinalAssembly2752.lean:36-47` types and prove `hH1_closed : 10^6 * largeBill coreHeavy ≤ 71358/100`.
   - Sync `lakefile.toml`, push `bramcohen/neon-1-heavy-s1b`, and report to `primary` + `neon-2`.
