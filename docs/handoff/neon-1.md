# Handoff — `neon-1`

Updated: 2027-01-01T09:45Z

## Completed & Pushed Branches
1. **`Low.joint` (`6.2.2.10`–`6.2.2.11`, M1–M3 & M9–M12)**:
   - Branch: `bramcohen/neon-1-joint-prefix` @ `d40fad05eddbecbe4365b8b5a6577b4e5732b040` (base `40a0e93077`).
   - Probes: `Uniform2752InteriorJointHistoryPrefix`, `Uniform2752InteriorJointProductProof`.

2. **`Heavy.finalDate` (`3.4`, all 408 cells closed under `C5+.3`)**:
   - Branch: `bramcohen/neon-1-heavy-finaldate` @ `cf3a52a4684e20488ab007c3beff30f68da32692` (cleanly merged into `bramcohen/neon-1-heavy-s1b`).
   - Probes: `HeavyFinalCell2_45_43`, `HeavyFinalDate2752`.

3. **`Heavy.firstRetained` (`3.2`) + `Heavy.middleRetained` (`3.3`) — ALL 51 cells closed under `C5+.1` + `C5+.2`**:
   - Branch: `bramcohen/neon-1-heavy-s1b` (merged with `heavy-finaldate`).
   - Probes: `Uniform2752S1bQ30Ready`, `Uniform2752S1bAll`.

4. **`Heavy.sweepRetained` (`3.1`) — pushed on `bramcohen/neon-1-heavy-s1b` @ `994f58a2889877e35f5635db3230ddfba1e42230`**:
   - **Stage 1 (`3.1.1` + `3.1.4`)**: `PriceEightReady2752`, `Sweep{16,32,64}Ready2752`, and 11 `w2-heavy-retained` sweep bridge modules (`Uniform2752LargeSweep{Gate,Crossing,Products,Limits,Support,Index,Rank,Entries,Refined,Profile,ProfileCap}`).
   - **Stage 2 (`3.1.3`)**: `Uniform2752SweepDirected{,16,32,64}` (`6994f72721`) — reuses `S1b.selectBoxK` + `Packed.terminal` + 88-bit `rho` + `2^200` pure-`ℕ` backward DP across all 78 rows.
   - **Stage 3 (`3.1.2` — all numeric certificates & transport/wave/selection/transfer modules pushed)**:
     - `Uniform2752SweepTransport` (`0f19ca3257`)
     - `Uniform2752SweepWaveBooks` (`f6da6db88a`, `q = 46..73`)
     - `Uniform2752SweepSelection` + `Uniform2752SweepSelectionCert` (`90c9c5e36c`, 166 ratio tables)
     - `Uniform2752SweepTransfer` + `Uniform2752SweepTransferGraph` + `Uniform2752SweepTransferSound` (`994f58a288`, `markerJ_eq_dot8` + `plainDAG_valid` + `guardDAG_valid`)
     - `Uniform2752SweepDonorCert{16,32,64}` (`2fffdaa7df`, all 624 triples)

## Remaining Steps to Finish `HeavyInputs` (`3.1` + Assembly)
1. **Fix any VM build failures FIRST** on `heavy-s1b`, `heavy-finaldate`, or `joint-prefix` when `primary` reports them.
2. **Finish Stage 3 (`3.1.2` symbolic donor bridge)**:
   - `Uniform2752SweepDonor.lean`: wire `Uniform2752LargeSweepEvent.event_price` + `lagProcess` + `active_acquire` + `Markers.cover` + `Contacts.Cover.covered_cells` + `physical_incoming` + `tip_rounded` + `Tariff.named_pool` + `UnionLaw.price_from_positions` + `profile_cap` to discharge `cap` of `SweepDirected.sweep_of_directed_check`.
   - `Uniform2752SweepRetained.lean`: prove `sweepRetained_closed` at exact `Uniform2752FinalAssembly2752.lean:36-38` type.
3. **Stage 4 (`src/Uniform2752HeavyInputs2752.lean`)**:
   - Assemble `heavyInputs_closed : LargePort.HeavyInputs` from `sweepRetained_closed` (`3.1`), `firstRetained_closed` (`3.2`), `middleRetained_closed` (`3.3`), `finalDate_closed` (`3.4`), plus `hH1_closed : 10^6 * largeBill coreHeavy ≤ 71358/100`.
   - Sync `lakefile.toml`, push `bramcohen/neon-1-heavy-s1b`, and report to `primary` + `neon-2`.
