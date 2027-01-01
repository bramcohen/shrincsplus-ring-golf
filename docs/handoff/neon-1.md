# Handoff — `neon-1`

Updated: 2027-01-01T09:44Z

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

4. **`Heavy.sweepRetained` (`3.1`) — pushed on `bramcohen/neon-1-heavy-s1b` @ `388a26cb5cddd98e9f44168422bed3812fd6ac7b`**:
   - **Stage 1 (`3.1.1` + `3.1.4`)**: Imported `PriceEightReady2752.lean`, `Sweep{16,32,64}Ready2752.lean`, and 11 `w2-heavy-retained` sweep bridge modules (`Uniform2752LargeSweep{Gate,Crossing,Products,Limits,Support,Index,Rank,Entries,Refined,Profile,ProfileCap}.lean`).
   - **Stage 2 (`3.1.3`)**: `Uniform2752SweepDirected.lean` + `Uniform2752SweepDirected{16,32,64}.lean` (`6994f72721`) — reuses `S1b.selectBoxK` (`LawBox`, 0 new rank tables) + `Packed.terminal` (0 new guard tables) + 88-bit `rho` + `2^200` pure-`ℕ` backward DP across all 78 rows (`worst relative gap 3.21e-8` at `(32, 47)`). Reported to `primary` + `neon-2`.
   - **Stage 3 (`3.1.2` physical sweep cap — building blocks pushed)**:
     - `Uniform2752SweepTransport.lean` (`0f19ca3257`): `sweepTimeline`, `sweepTariff` (`normal = 1`, `j = 44`, `Slots.pass 44` unconditionally true), `sweepTariff_entry_le` (connecting `Tariff.entry` to `sweepEntry` via `Rank.direct_eq`, `Rank.bill_le`, `Nat.descFactorial_le_pow`), `sweep_regular_joined`, `sweep_counts_of_encode`.
     - `Uniform2752SweepWaveBooks.lean` (`f6da6db88a`): certified `Wave.valid q z` and `Wave.Cyclic.Book q z u d` for all 28 loads `q = 46..73` in one file (`decide +kernel`).
     - `Uniform2752SweepSelection.lean` + `Uniform2752SweepSelectionCert.lean` (`90c9c5e36c`): pure-`Int`/`ℕ` `cumulantInt`/`mixedInt`/`chosenInt` matching `Donor.cumulant`/`Donor.mixed`, `checkRatioEntry`, `checkRootSelection`, `checkLateRoot` + `checkLateRoot_sound`, and all 166 distinct `(r, d)` ratio tables (`38 KB`, `ratios_ok`).
     - `Uniform2752SweepTransfer.lean` (`388a26cb5c`): `columnsAt`, `rollRows`, `transferMax`, `checkTurnPrice`, `checkGuardPrice`, `checkTripleTransfer`.

## Remaining Steps to Finish `HeavyInputs` (`3.1` + Assembly)
1. **Fix any VM build failures FIRST** on `heavy-s1b`, `heavy-finaldate`, or `joint-prefix` when `primary` reports them.
2. **Finish Stage 3 (`3.1.2`)**:
   - Upgrade `Uniform2752SweepTransfer.lean` to use the deduplicated `graph(False)` (`8,937` edges) / `graph(True)` (`27,522` edges) DAG (58× faster than direct `rollRows`) and connect `transferMax` to `Donor.physical_incoming`.
   - Emit `Uniform2752SweepDonorCert{16,32,64}.lean` verifying `checkTripleSelection` + `checkTripleTransfer` for all 624 `(k, q, e)` triples by `decide +kernel`.
   - Write `Uniform2752SweepDonor.lean` wiring `Uniform2752LargeSweepEvent.event_price` + `lagProcess` + `active_acquire` + `Markers.cover` + `Contacts.Cover.covered_cells` + `physical_incoming` + `tip_rounded` + `Tariff.named_pool` + `UnionLaw.price_from_positions` + `profile_cap` to discharge `cap` of `SweepDirected.sweep_of_directed_check`.
   - Write `Uniform2752SweepRetained.lean` proving `sweepRetained_closed` at exact `Uniform2752FinalAssembly2752.lean:36-38` type.
3. **Stage 4 (`src/Uniform2752HeavyInputs2752.lean`)**:
   - Assemble `heavyInputs_closed : LargePort.HeavyInputs` from `sweepRetained_closed` (`3.1`), `firstRetained_closed` (`3.2`), `middleRetained_closed` (`3.3`), `finalDate_closed` (`3.4`), plus `hH1_closed : 10^6 * largeBill coreHeavy ≤ 71358/100`.
   - Sync `lakefile.toml`, push `bramcohen/neon-1-heavy-s1b`, and report to `primary` + `neon-2`.
