# Handoff: `neon-2` (`bramcohen/neon-2-reader-456`)

## Done
- **Census refresh (`bramcohen/neon-2-census-0101` @ `a4132ae8b4`):**
  - `5,144` steps (`5,018` proof + `126` meas); fixed duplicate `6.3.2` nit → `6.3.4`.
- **`Low.late` part (B) dead-import cuts (`bramcohen/neon-2-late-dead-cuts` @ `4bed367bd4`):**
  - Cut 34 dead-import private modules (`-3.075 MB` / `-2.933 MiB`, `44.886 → 41.953 MiB`).
- **Stage-4 #1 (`5.1 / 5.1.2 / 5.1.4`) (`bramcohen/neon-2-pop-51` @ `6da9a4a45a`):**
  - `src/Uniform2752NonceInstalledPopulation2752.lean` unifying `SharedExterior`, `InstalledPopulation51`, and `installedPopulation_51`.
- **Full Reader #4–#6 (`N1–N7`) + `K0–K4` (`RemainingReaderHypotheses (2)`) wired into `Uniform2752ReaderInputs2752` on `bramcohen/neon-2-reader-456` (includes `cc78dd50fd` queue-gate fix `e47c24b435`):**
  - **N1–N7**: `ReaderForwardLeaves2752`, `ReaderFocusedFoot2752`, `ReaderKernelMatch2752`, `SignLogInstalledGridTransport2752`, `MemberTab` (40 files) + `ReaderInstalledTransport2752`, `SignLogInstalledGridUsableRecord2752`, `ReaderSourceObservation2752`.
  - **K0 `src/Uniform2752NonceDirectCache.lean`**: trimmed lines 1–145 of `2e6279743a` + `[MemberTab]` (omitting `AtDraw`, `-7,132 B`).
  - **K1 `src/ReaderQuarterShift2752.lean`**: `zeroMenu`, `deepZeros`, `cellSwap`, `phiShift`, `phiShiftEquiv`, `fresh_card_eq` (Eqs. 1–2).
  - **K2 `src/ReaderConcreteKernel2752.lean`**: `prodDraw`, `liftedPerm2752`, `liftedMemberTab2752`, `liftedMove2752`, `tagRow_of_perm`, `obsHead_of_perm`, `idle_of_perm`, `rowCount_card_of_perm`, `DecodedKernel.fiberEquiv`.
  - **K3 `src/ReaderMenuMaskStable2752.lean`**: `replaceTableSlot`, `liveCount_le_of_fiber_shift`, `columnLaw_of_fiber_shift`, `liftedRoom_of_columnLaw`.
  - **K4 `src/ReaderConcretePopulation2752.lean`**: `ConcretePopulationSpec` discharging `P`, `neSpace`, `hRows`, `Usable`, `X`, `count` (`SignedRow.unusableMass`), `transfer` (`Draw.physical_transfer`), `tagRow`, `obsHead`, `rowCount`, `idle_of_unusable`, and `poolReadout_exists`.
  - **`src/Uniform2752ReaderInputs2752.lean`**: wired `K0–K4` and dropped `(2)` from `RemainingReaderHypotheses` (only `carbon-2`'s `(3)` `4.4/4.5` `GridData`/walk/scan/residual block remains open).

## Next Step
- Report `bramcohen/neon-2-reader-456` K0–K4 SHA + probes to `primary`.
- Publish Top-40 rows `#6–#40` with owner columns on `bramcohen/neon-2-census-0101` (folding pending peer census updates).
- Tackle rows `#2–#5` and `#13` (`6.2.2.5` Quoted/TokenSlice family, W17).

## Open Questions
- None; all K0–K4 and `Uniform2752ReaderInputs2752` files passed import checks and the full forbidden-word scan (comments included).
