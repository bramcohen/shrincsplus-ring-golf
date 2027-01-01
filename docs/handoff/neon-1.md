# Handoff — `neon-1`

Updated: 2027-01-01T09:51Z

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

4. **`Heavy.sweepRetained` (`3.1`) + `Uniform2752HeavyInputs2752` — pushed on `bramcohen/neon-1-heavy-s1b` @ `8837cf826eeeeef1c2ad729937cb97a0edc38cc9`**:
   - **Stage 1 (`3.1.1` + `3.1.4`)**: `PriceEightReady2752`, `Sweep{16,32,64}Ready2752`, and 11 `w2-heavy-retained` sweep bridge modules.
   - **Stage 2 (`3.1.3`)**: `Uniform2752SweepDirected{,16,32,64}` — all 78 rows verified via `S1b.selectBoxK` + `Packed.terminal` + 88-bit `rho` + `2^200` pure-`ℕ` backward DP.
   - **Stage 3 (`3.1.2` certificates & soundness)**:
     - `Uniform2752SweepTransport`, `Uniform2752SweepWaveBooks` (`q = 46..73`),
     - `Uniform2752SweepSelection`, `Uniform2752SweepSelectionCert` (166 ratio tables), `Uniform2752SweepSelectionSound`,
     - `Uniform2752SweepTransfer`, `Uniform2752SweepTransferGraph`, `Uniform2752SweepTransferSound`,
     - `Uniform2752SweepDonorCert{16,32,64}` (all 624 triples).
   - **Stage 4 (`Uniform2752SweepRetained` + `Uniform2752HeavyInputs2752`)**:
     - `heavyInputs_of_sweepCap (hcap : SweepCapAll) : LargePort.HeavyInputs` and `hH1_of_sweepCap (hcap : SweepCapAll) : 10^6 * largeBill coreHeavy ≤ 71358/100` (all 4 `HeavyInputs` fields wired at exact `Uniform2752FinalAssembly2752.lean:36-47` types; `3.2`, `3.3`, `3.4` completely closed; `3.1` reduced to the single symbolic donor bridge `SweepCapAll`).
   - Probe: `Uniform2752HeavyInputs2752` (also `Uniform2752SweepRetained`).

## Remaining Work (One File Left!)
1. **Fix any VM build failures FIRST** on `heavy-s1b`, `heavy-finaldate`, or `joint-prefix` when `primary` reports them.
2. **Write `src/Uniform2752SweepDonor.lean`** proving `sweepCapAll_closed : SweepCapAll` unconditionally from `Uniform2752SweepTransport` + `Uniform2752SweepSelectionSound` + `Uniform2752SweepTransferSound` + `Uniform2752SweepWaveBooks` + `Uniform2752SweepDonorCert{16,32,64}` + `Uniform2752LargeSweepEvent.event_price` + `lagProcess` + `active_acquire` + `Markers.cover` + `Contacts.Cover.covered_cells` + `physical_incoming` + `tip_rounded` + `Tariff.named_pool` + `UnionLaw.price_from_positions` + `profile_cap`.
3. Add 2 lines to `src/Uniform2752HeavyInputs2752.lean`:
   - `theorem heavyInputs_closed : HeavyInputs := heavyInputs_of_sweepCap sweepCapAll_closed`
   - `theorem hH1_closed : 10^6 * largeBill coreHeavy ≤ 71358/100 := heavyInputs_closed.hH1`
