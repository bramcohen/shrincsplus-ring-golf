# Lean Proof Checklist (`images2752.Security` & `Certificate`)

> Auto-generated from `docs/lean/checklist.toml` (`stage-ii-v1`) via `python3 -B tools/checklist.py --render`.

## Summary Counts

| Bucket | Count | Meaning |
| :--- | ---: | :--- |
| **Checked** | **0** | Written (`sha`) + VM built (`job`, rc 0, no `sorryAx`) + independently audited (`SOUND`) |
| Built (awaiting audit) | 0 | Written + VM built, not yet audited `SOUND` |
| Audited (awaiting VM build) | 4 | Written + audited `SOUND`, VM job not yet recorded |
| Written (awaiting VM + audit) | 51 | Written at a recorded `sha`, neither VM-built nor audited |
| Unwritten | 41 | Not yet written (or only a premise pass-through) |
| **Total items** | **96** | Closed dependency graph rooted at `CERT` |

## Gates

| Gate | Criterion | Measured | Owner | Status |
| :--- | :--- | :--- | :--- | :---: |
| `GATE.size` | Packaged submission tarball <= 33,554,432 B (32.000 MiB) | neon-3 full-scope central 34.99 MiB at 7d3387c6bf (+2.99 MiB); TrimBlockTree cf50b76c7c (-1.38 MB raw, -510 mods) pending full-scope measurement | `neon-3` | **FAIL** |
| `GATE.files` | Packaged submission file count <= 1,000 files | 493 / 1,000 entries on int3 (pack2752 v4) | `neon-3` | **PASS** |
| `GATE.time` | Full clean Linux build <= 34,500 s wall on 2 CPUs (budget under 36,000 s cap) | Full clean assembly build pending | `primary` | **PENDING** |
| `GATE.memory` | Peak <= 24 GiB for whole build with lake running 2 jobs (each module <= 11 GiB on Linux) | Per-module split and full-scope peak pending | `primary` | **PENDING** |
| `GATE.axioms` | Zero sorryAx, zero forbidden keywords (incl. comments), only standard axioms (propext, Classical.choice, Quot.sound), and skipKernelTC verified off at packaging | Checked per-branch; final full-closure and packaging skipKernelTC audit pending | `opus-b1` | **PENDING** |

## Unowned Items (16)

| ID | Module.Theorem | Statement |
| :--- | :--- | :--- |
| `CERT.2` | `SignLogCompleteRows2752.images2752_complete_rows` | `Alias29.U2752.images2752.Completeness` |
| `CERT.2.1` | `Top2752KeygenTie.keygen_tie_and_budget` | `∃ b, b.bound < CYCLE_LIMIT ∧ (∀ sk, ∃ T : KeygenTie.Tie sk, KeygenTie.budgetOf T = b ∧ T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK))` |
| `CERT.2.2` | `Uniform2752KeyFailure.keygen_empty_root_witness` | `∀ sk, ∃ (D : Finset Query) (x : ∀ j : Site, Draw (D → BitVec 256) j), footprint (liftM (KeygenTie.plan.lost sk)) ⊆ D ∧ (∀ g, evalWithAnswerFn (extend D ∅ g) (KeygenTie.plan.tree sk) = none → EmptyRoot x g)` |
| `CERT.2.3` | `SignLogComplete2752.issued_signing_and_verify` | `∃ (Salt Body : Type) (fuel slots : ℕ) (wire : Issued.Wire images2752.sizes.signature Salt Body) (query : Message → Salt → Query) (accepts : Hash → Message → PublicKey → Body → BitVec 256 → Prop), (∀ h sk m pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk → Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) fuel slots) ∧ (∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk))` |
| `CERT.2.4` | `SignLogMarkTail2752.target_stages_has_rows` | `∀ sk m μ, SignerLog.Scan.TargetStages.HasRows sk m μ` |
| `CERT.2.5` | `SignLogMarkTail2752.target_stages_actual_cover` | `∀ sk m, SignerLog.Scan.TargetStages.ActualCover sk m` |
| `CERT.3` | `SignAdaptiveMoment.images2752_compressionBudgets_iff` | `Alias29.U2752.images2752.CompressionBudgets` |
| `CERT.3.1` | `KeygenAdaptiveMoment.images2752_keygen_compression_moment` | `∀ sk : SecretKey, Adaptive.price (blockRate BUDGET_KEYGEN) (images2752.run .keygen sk) (fun _ _ => 1) ∅ ≤ (2 : ℝ)^16` |
| `CERT.3.1.1` | `KeygenTreeMoment.keygen_local_path` | `∀ sk : SecretKey, ∃ b d, b.bound < CYCLE_LIMIT ∧ Keygen.Local images2752 b d sk` |
| `CERT.3.1.2` | `KeygenAdaptiveMoment.keygen_price_le_2_16` | `∀ sk : SecretKey, Keygen.Local images2752 b d sk → Adaptive.price (blockRate BUDGET_KEYGEN) (images2752.run .keygen sk) (fun _ _ => 1) ∅ ≤ (2 : ℝ)^16` |
| `CERT.8.2.1` | `Top2752KeygenTie.keyEvidence` | `KeyEvidence images2752 A (census 7.7.1)` |
| `R.7` | `Uniform2752ReaderLogRecord.reader_factors` | `RowFactors (D := D) κ (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.10)` |
| `L.1.1.1` | `SourceLowLoad06_2752.finalRow_loads_00_09` | `∀ t : Fin 28, t.val < 10 → finalRow t = true (Load06 probe written at 4a495fcaa1)` |
| `L.1.1.2` | `SourceLowLoad10_2752.finalRow_loads_10_19` | `∀ t : Fin 28, 10 ≤ t.val ∧ t.val < 20 → finalRow t = true` |
| `L.1.1.3` | `SourceLowLoad20_2752.finalRow_loads_20_27` | `∀ t : Fin 28, 20 ≤ t.val → finalRow t = true` |
| `L.3.4` | `Uniform2752InteriorParamIntegrated.interior_exact_sum_bound` | `257 * exactSum f ≤ 572283269120 across the 75 priced pairs (census 6.2.3)` |

## Dependency Tree

- [ ] **`CERT`** [ W  B  A] `Uniform2752Certificate2752.images2752_certificate` (owner: `primary`)
  - [ ] **`CERT.1`** [xW  B  A] `Images2752.images2752_admission` (owner: `main`)
  - [ ] **`CERT.2`** [ W  B  A] `SignLogCompleteRows2752.images2752_complete_rows` (owner: *unowned*)
    - [ ] **`CERT.2.1`** [ W  B  A] `Top2752KeygenTie.keygen_tie_and_budget` (owner: *unowned*)
    - [ ] **`CERT.2.2`** [ W  B  A] `Uniform2752KeyFailure.keygen_empty_root_witness` (owner: *unowned*)
      - [ ] **`CERT.2.1`** [ W  B  A] `Top2752KeygenTie.keygen_tie_and_budget` (owner: *unowned*) *(see above)*
    - [ ] **`CERT.2.3`** [ W  B  A] `SignLogComplete2752.issued_signing_and_verify` (owner: *unowned*)
    - [ ] **`CERT.2.4`** [ W  B  A] `SignLogMarkTail2752.target_stages_has_rows` (owner: *unowned*)
    - [ ] **`CERT.2.5`** [ W  B  A] `SignLogMarkTail2752.target_stages_actual_cover` (owner: *unowned*)
  - [ ] **`CERT.3`** [ W  B  A] `SignAdaptiveMoment.images2752_compressionBudgets_iff` (owner: *unowned*)
    - [ ] **`CERT.3.1`** [ W  B  A] `KeygenAdaptiveMoment.images2752_keygen_compression_moment` (owner: *unowned*)
      - [ ] **`CERT.3.1.1`** [ W  B  A] `KeygenTreeMoment.keygen_local_path` (owner: *unowned*)
        - [ ] **`CERT.2.1`** [ W  B  A] `Top2752KeygenTie.keygen_tie_and_budget` (owner: *unowned*) *(see above)*
      - [ ] **`CERT.3.1.2`** [ W  B  A] `KeygenAdaptiveMoment.keygen_price_le_2_16` (owner: *unowned*)
        - [ ] **`CERT.3.1.1`** [ W  B  A] `KeygenTreeMoment.keygen_local_path` (owner: *unowned*) *(see above)*
    - [ ] **`CERT.3.2`** [ W  B  A] `SignLogCapMoment2752.images2752_sign_compression_moment` (owner: `neon-1`)
      - [ ] **`CERT.3.2.1`** [xW  B  A] `SignLogCapMoment2752.continuation_room_and_rate` (owner: `neon-1`)
      - [ ] **`CERT.3.2.2`** [xW  B  A] `SignLogCapMomentSetup2752.setup_of_builder_scan` (owner: `neon-1`)
        - [ ] **`CERT.3.2.1`** [xW  B  A] `SignLogCapMoment2752.continuation_room_and_rate` (owner: `neon-1`) *(see above)*
      - [ ] **`CERT.3.2.3`** [xW  B  A] `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` (owner: `neon-1`)
        - [ ] **`CERT.3.2.2`** [xW  B  A] `SignLogCapMomentSetup2752.setup_of_builder_scan` (owner: `neon-1`) *(see above)*
      - [ ] **`CERT.3.2.4`** [xW  B  A] `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` (owner: `neon-1`)
        - [ ] **`CERT.3.2.2`** [xW  B  A] `SignLogCapMomentSetup2752.setup_of_builder_scan` (owner: `neon-1`) *(see above)*
      - [ ] **`CERT.3.2.5`** [xW  B  A] `SignLogCapMomentReplay2752.shared_of_unread` (owner: `neon-1`)
        - [ ] **`CERT.3.2.3`** [xW  B  A] `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` (owner: `neon-1`) *(see above)*
        - [ ] **`CERT.3.2.4`** [xW  B  A] `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` (owner: `neon-1`) *(see above)*
      - [ ] **`CERT.3.2.6`** [ W  B  A] `SignLogCapMomentFlow2752.sign_price_le_2_16` (owner: `neon-1`)
        - [ ] **`CERT.3.2.1`** [xW  B  A] `SignLogCapMoment2752.continuation_room_and_rate` (owner: `neon-1`) *(see above)*
        - [ ] **`CERT.3.2.2`** [xW  B  A] `SignLogCapMomentSetup2752.setup_of_builder_scan` (owner: `neon-1`) *(see above)*
        - [ ] **`CERT.3.2.3`** [xW  B  A] `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` (owner: `neon-1`) *(see above)*
        - [ ] **`CERT.3.2.4`** [xW  B  A] `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` (owner: `neon-1`) *(see above)*
        - [ ] **`CERT.3.2.5`** [xW  B  A] `SignLogCapMomentReplay2752.shared_of_unread` (owner: `neon-1`) *(see above)*
  - [ ] **`CERT.4`** [xW  B  A] `SignLogAdmission2752.images2752_verification_cycles` (owner: `main`)
  - [ ] **`CERT.5`** [xW  B  A] `SignLogAdmission2752.images2752_verification_cycle_limit` (owner: `main`)
  - [ ] **`CERT.6`** [xW  B  A] `SignLogAdmission2752.images2752_verification_compression_limit` (owner: `main`)
  - [ ] **`CERT.7`** [xW  B  A] `Uniform2752FinalAssembly2752.images2752_security_of_inputs` (owner: `primary`)
    - [ ] **`R.1`** [xW  B  A] `SignLogInstalledGridScope2752.scope_log` (owner: `neon-2`)
    - [ ] **`R.2`** [xW  B xA] `ReaderPaidCylinder2752.reader_ft` (owner: `neon-2`)
    - [ ] **`R.3`** [xW  B xA] `ReaderPaidCylinder2752.reader_fs` (owner: `neon-2`)
    - [ ] **`R.4`** [xW  B xA] `ReaderPaidCylinder2752.reader_fb` (owner: `neon-2`)
    - [ ] **`R.5`** [xW  B xA] `ReaderPaidCylinder2752.reader_fo` (owner: `neon-2`)
    - [ ] **`R.6`** [xW  B  A] `Uniform2752ReaderInputs2752.reader_rows` (owner: `neon-2`)
    - [ ] **`R.7`** [ W  B  A] `Uniform2752ReaderLogRecord.reader_factors` (owner: *unowned*)
    - [ ] **`R.8`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_T` (owner: `neon-2`)
      - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`)
        - [ ] **`R.13.2.1`** [xW  B  A] `ReaderConcreteKernel2752.prodDraw_and_liftedPerm2752` (owner: `carbon-3`)
        - [ ] **`R.13.2.2`** [ W  B  A] `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` (owner: `carbon-3`)
          - [ ] **`R.13.2.1`** [xW  B  A] `ReaderConcreteKernel2752.prodDraw_and_liftedPerm2752` (owner: `carbon-3`) *(see above)*
    - [ ] **`R.9`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_rep` (owner: `neon-2`)
      - [ ] **`R.8`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_T` (owner: `neon-2`) *(see above)*
    - [ ] **`R.10`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_hu` (owner: `neon-2`)
      - [ ] **`R.8`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_T` (owner: `neon-2`) *(see above)*
    - [ ] **`R.11`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_full` (owner: `neon-2`)
      - [ ] **`R.8`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_T` (owner: `neon-2`) *(see above)*
    - [ ] **`R.12`** [ W  B  A] `Uniform2752ReaderInputs2752.TagLeafProjection.panels` (owner: `carbon-3`)
      - [ ] **`R.8`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_T` (owner: `neon-2`) *(see above)*
      - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
    - [ ] **`R.13`** [xW  B  A] `Uniform2752ReaderInputs2752.boundsOpenOfInputs` (owner: `neon-2`)
      - [ ] **`R.13.1`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.count` (owner: `neon-2`)
        - [ ] **`R.9`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_rep` (owner: `neon-2`) *(see above)*
        - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
      - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
      - [ ] **`R.13.3`** [ W  B  A] `ReaderSourceObservation2752.localPay_of_suffix_bill` (owner: `carbon-2`)
        - [ ] **`R.12`** [ W  B  A] `Uniform2752ReaderInputs2752.TagLeafProjection.panels` (owner: `carbon-3`) *(see above)*
        - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
        - [ ] **`R.13.5`** [ W  B  A] `Uniform2752ReaderInputs2752.grid_walk_fits_launch` (owner: `carbon-2`)
          - [ ] **`R.13.5.1`** [ W  B  A] `ReaderRemaining44_2752.r6_classifier_and_joinTape_coupling` (owner: `carbon-2`)
            - [ ] **`R.13.4`** [ W  B  A] `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` (owner: `carbon-2`)
              - [ ] **`R.13.4.1`** [xW  B  A] `Uniform2752ReaderAgreeStep2752.agreeStep_of_issued_bridge` (owner: `neon-2`)
                - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
                - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`)
                  - [ ] **`R.9`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_rep` (owner: `neon-2`) *(see above)*
                  - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
                  - [ ] **`R.14.1`** [ W  B  A] `ReaderMenuMaskStable2752.concrete_columnLaw` (owner: `carbon-3`)
                    - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
              - [ ] **`R.13.4.2`** [ W  B  A] `ReaderRemaining45_2752.issued_evidence_on_back` (owner: `carbon-2`)
                - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
                - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`) *(see above)*
            - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`) *(see above)*
          - [ ] **`R.13.5.2`** [ W  B  A] `ReaderRemaining44_2752.concrete_gd_fits_and_signal` (owner: `carbon-2`)
            - [ ] **`R.13.5.1`** [ W  B  A] `ReaderRemaining44_2752.r6_classifier_and_joinTape_coupling` (owner: `carbon-2`) *(see above)*
      - [ ] **`R.13.4`** [ W  B  A] `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` (owner: `carbon-2`) *(see above)*
      - [ ] **`R.13.5`** [ W  B  A] `Uniform2752ReaderInputs2752.grid_walk_fits_launch` (owner: `carbon-2`) *(see above)*
      - [ ] **`R.13.6`** [ W  B  A] `ReaderRowCharges2752.grid_hit_and_budget` (owner: `neon-1`)
        - [ ] **`R.13.6.1`** [ W  B  A] `ReaderRowCharges2752.hit_dq_mid_up_j_bounds` (owner: `neon-1`)
          - [ ] **`R.13.5`** [ W  B  A] `Uniform2752ReaderInputs2752.grid_walk_fits_launch` (owner: `carbon-2`) *(see above)*
          - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`) *(see above)*
        - [ ] **`R.13.6.2`** [ W  B  A] `ReaderRowCharges2752.mass_transfer_and_pointwise_budget` (owner: `neon-1`)
          - [ ] **`R.13.6.1`** [ W  B  A] `ReaderRowCharges2752.hit_dq_mid_up_j_bounds` (owner: `neon-1`) *(see above)*
      - [ ] **`R.13.7`** [ W  B  A] `Uniform2752NonceInstalledPopulation2752.grid_population_residuals` (owner: `neon-2`)
        - [ ] **`R.13.1`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.count` (owner: `neon-2`) *(see above)*
        - [ ] **`R.13.4`** [ W  B  A] `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` (owner: `carbon-2`) *(see above)*
        - [ ] **`R.13.6`** [ W  B  A] `ReaderRowCharges2752.grid_hit_and_budget` (owner: `neon-1`) *(see above)*
        - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`) *(see above)*
    - [ ] **`R.14`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.transfer` (owner: `neon-2`)
      - [ ] **`R.1`** [xW  B  A] `SignLogInstalledGridScope2752.scope_log` (owner: `neon-2`) *(see above)*
      - [ ] **`R.9`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_rep` (owner: `neon-2`) *(see above)*
      - [ ] **`R.14.1`** [ W  B  A] `ReaderMenuMaskStable2752.concrete_columnLaw` (owner: `carbon-3`) *(see above)*
      - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`) *(see above)*
      - [ ] **`CERT.2`** [ W  B  A] `SignLogCompleteRows2752.images2752_complete_rows` (owner: *unowned*) *(see above)*
    - [ ] **`L.1`** [xW  B  A] `SourceLowBridge2752.low_rows_of_final` (owner: `neon-2`)
      - [ ] **`L.1.1`** [xW  B  A] `SourceLowBridge2752.finalCertificate_of_rows` (owner: `neon-2`)
        - [ ] **`L.1.1.1`** [ W  B  A] `SourceLowLoad06_2752.finalRow_loads_00_09` (owner: *unowned*)
        - [ ] **`L.1.1.2`** [ W  B  A] `SourceLowLoad10_2752.finalRow_loads_10_19` (owner: *unowned*)
        - [ ] **`L.1.1.3`** [ W  B  A] `SourceLowLoad20_2752.finalRow_loads_20_27` (owner: *unowned*)
    - [ ] **`L.2`** [xW  B  A] `SourceLowBridge2752.low_terminal_of_final` (owner: `neon-2`)
      - [ ] **`L.1.1`** [xW  B  A] `SourceLowBridge2752.finalCertificate_of_rows` (owner: `neon-2`) *(see above)*
    - [ ] **`L.3`** [ W  B  A] `Uniform2752InteriorParamIntegrated.interior_joint_bound` (owner: `carbon-2`)
      - [ ] **`L.3.1`** [xW  B  A] `Uniform2752InteriorQuotedAssembly.quoted_slices_75` (owner: `neon-2`)
      - [ ] **`L.3.2`** [ W  B  A] `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` (owner: `carbon-2`)
        - [ ] **`L.3.3`** [xW  B  A] `Uniform2752InteriorJointNontripleCatalog.firstNontriple` (owner: `opus-b1`)
          - [ ] **`L.3.3.1`** [xW  B  A] `Uniform2752InteriorJointConcreteLayout.firstRank_and_encoding` (owner: `opus-b1`)
          - [ ] **`L.3.3.2`** [xW  B  A] `Uniform2752InteriorJointHRefLevels.hrefPrices_bill_le` (owner: `opus-b1`)
            - [ ] **`L.3.3.1`** [xW  B  A] `Uniform2752InteriorJointConcreteLayout.firstRank_and_encoding` (owner: `opus-b1`) *(see above)*
          - [ ] **`L.3.3.3`** [xW  B  A] `Uniform2752InteriorBandGridBill.grid_bill` (owner: `opus-b1`)
            - [ ] **`L.3.3.1`** [xW  B  A] `Uniform2752InteriorJointConcreteLayout.firstRank_and_encoding` (owner: `opus-b1`) *(see above)*
          - [ ] **`L.3.3.4`** [xW  B  A] `Uniform2752InteriorJointNontripleCatalog.classPrices_and_firstNontriple` (owner: `opus-b1`)
            - [ ] **`L.3.3.2`** [xW  B  A] `Uniform2752InteriorJointHRefLevels.hrefPrices_bill_le` (owner: `opus-b1`) *(see above)*
            - [ ] **`L.3.3.3`** [xW  B  A] `Uniform2752InteriorBandGridBill.grid_bill` (owner: `opus-b1`) *(see above)*
      - [ ] **`L.3.3`** [xW  B  A] `Uniform2752InteriorJointNontripleCatalog.firstNontriple` (owner: `opus-b1`) *(see above)*
      - [ ] **`L.3.4`** [ W  B  A] `Uniform2752InteriorParamIntegrated.interior_exact_sum_bound` (owner: *unowned*)
        - [ ] **`L.3.1`** [xW  B  A] `Uniform2752InteriorQuotedAssembly.quoted_slices_75` (owner: `neon-2`) *(see above)*
        - [ ] **`L.3.2`** [ W  B  A] `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` (owner: `carbon-2`) *(see above)*
    - [ ] **`L.4`** [xW  B  A] `Uniform2752LatePort.lateSum2752` (owner: `neon-2`)
      - [ ] **`L.4.1`** [xW  B  A] `FastEndDP2752.fast_end_dp` (owner: `neon-3`)
      - [ ] **`L.4.2`** [xW  B  A] `Uniform2753Sides.Sides.cost_eq` (owner: `neon-2`)
      - [ ] **`L.4.3`** [xW  B  A] `Uniform2752LateDirectLow6.low_345_and_6_and_open_weighted` (owner: `neon-2`)
        - [ ] **`L.4.5`** [xW  B  A] `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` (owner: `neon-2`)
          - [ ] **`L.4.1`** [xW  B  A] `FastEndDP2752.fast_end_dp` (owner: `neon-3`) *(see above)*
      - [ ] **`L.4.4`** [xW  B  A] `Uniform2752LateWeightedRankTables.late_exact_and_rank_tables` (owner: `neon-2`)
      - [ ] **`L.4.5`** [xW  B  A] `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` (owner: `neon-2`) *(see above)*
      - [ ] **`L.4.6`** [xW  B  A] `Uniform2752LateProductFastDPProof.late_product_fast_dp` (owner: `neon-2`)
    - [ ] **`H.1`** [ W  B  A] `Uniform2752SweepBridge.heavy_sweepRetained` (owner: `neon-1`)
      - [ ] **`H.1.1`** [xW  B  A] `Uniform2752SweepDirected.sweep_of_directed_check` (owner: `neon-1`)
      - [ ] **`H.1.2`** [xW  B  A] `Uniform2752SweepTransferGraph.sweep_ready_and_transfer_graph` (owner: `neon-1`)
      - [ ] **`H.1.3`** [ W  B  A] `Uniform2752SweepBridge.sweep_directed_to_retained` (owner: `neon-1`)
        - [ ] **`H.1.1`** [xW  B  A] `Uniform2752SweepDirected.sweep_of_directed_check` (owner: `neon-1`) *(see above)*
        - [ ] **`H.1.2`** [xW  B  A] `Uniform2752SweepTransferGraph.sweep_ready_and_transfer_graph` (owner: `neon-1`) *(see above)*
    - [ ] **`H.2`** [xW  B  A] `Uniform2752S1bAll.firstRetained_closed` (owner: `neon-1`)
      - [ ] **`H.2.1`** [xW  B  A] `Uniform2752S1bCheckLoadFast.tables_of_load` (owner: `neon-1`)
    - [ ] **`H.3`** [xW  B  A] `Uniform2752S1bAll.middleRetained_closed` (owner: `neon-1`)
      - [ ] **`H.2.1`** [xW  B  A] `Uniform2752S1bCheckLoadFast.tables_of_load` (owner: `neon-1`) *(see above)*
    - [ ] **`H.4`** [xW  B  A] `HeavyFinalDate2752.finalDate_closed` (owner: `neon-1`)
      - [ ] **`H.4.1`** [xW  B  A] `HeavyFinalSlabs0.final_slabs_0_1_2` (owner: `neon-1`)
    - [ ] **`S.1`** [xW  B  A] `Alias29CachedRows.cached_rows_and_integer_step` (owner: `neon-3`)
    - [ ] **`S.2`** [xW  B  A] `Uniform2754ReplayVerified15.load_15_to_21_split` (owner: `neon-3`)
    - [ ] **`S.3`** [xW  B  A] `ShrinkTrim2752.trim_block_tree_folded` (owner: `neon-3`)
  - [ ] **`CERT.8`** [ W  B  A] `SignLogCapTotalTermination2752.termination_of_walk` (owner: `opus-b1`)
    - [ ] **`CERT.8.1`** [xW  B  A] `SignLogCapComplete2752.keygen_termination` (owner: `main`)
    - [ ] **`CERT.8.2`** [ W  B  A] `SignLogCapTotalTermination2752.walk_at_top_and_key` (owner: `opus-b1`)
      - [ ] **`CERT.8.2.1`** [ W  B  A] `Top2752KeygenTie.keyEvidence` (owner: *unowned*)
        - [ ] **`CERT.2.1`** [ W  B  A] `Top2752KeygenTie.keygen_tie_and_budget` (owner: *unowned*) *(see above)*
      - [ ] **`CERT.8.2.2`** [xW  B  A] `SignLogCapWalkOfferLeft2752.holds_spend_and_offer_budget` (owner: `opus-b1`)
      - [ ] **`CERT.8.2.3`** [ W  B  A] `SignLogCapWalkLive2752.owner_walk_live_invariant` (owner: `carbon-3`)
      - [ ] **`CERT.8.2.4`** [ W  B  A] `SignLogCapWalkEdges2752.owner_walk_local_edges` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.2`** [xW  B  A] `SignLogCapWalkOfferLeft2752.holds_spend_and_offer_budget` (owner: `opus-b1`) *(see above)*
        - [ ] **`CERT.8.2.3`** [ W  B  A] `SignLogCapWalkLive2752.owner_walk_live_invariant` (owner: `carbon-3`) *(see above)*
    - [ ] **`CERT.8.3`** [xW  B  A] `SignLogCapComplete2752.verify_termination` (owner: `main`)

## Full Item Table

| ID | Boxes | Module.Theorem | Premises | Owner | SHA | Job | Auditor / Verdict | Statement |
| :--- | :---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `CERT` | `[ W  B  A]` | `Uniform2752Certificate2752.images2752_certificate` | `CERT.1`, `CERT.2`, `CERT.3`, `CERT.4`, `CERT.5`, `CERT.6`, `CERT.7`, `CERT.8` | `primary` | — | — | — | `∃ C, ShrincsGolf.Certificate Alias29.U2752.images2752 C` |
| `CERT.1` | `[xW  B  A]` | `Images2752.images2752_admission` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.Admission` |
| `CERT.2` | `[ W  B  A]` | `SignLogCompleteRows2752.images2752_complete_rows` | `CERT.2.1`, `CERT.2.2`, `CERT.2.3`, `CERT.2.4`, `CERT.2.5` | — | — | — | — | `Alias29.U2752.images2752.Completeness` |
| `CERT.2.1` | `[ W  B  A]` | `Top2752KeygenTie.keygen_tie_and_budget` | — | — | — | — | — | `∃ b, b.bound < CYCLE_LIMIT ∧ (∀ sk, ∃ T : KeygenTie.Tie sk, KeygenTie.budgetOf T = b ∧ T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK))` |
| `CERT.2.2` | `[ W  B  A]` | `Uniform2752KeyFailure.keygen_empty_root_witness` | `CERT.2.1` | — | — | — | — | `∀ sk, ∃ (D : Finset Query) (x : ∀ j : Site, Draw (D → BitVec 256) j), footprint (liftM (KeygenTie.plan.lost sk)) ⊆ D ∧ (∀ g, evalWithAnswerFn (extend D ∅ g) (KeygenTie.plan.tree sk) = none → EmptyRoot x g)` |
| `CERT.2.3` | `[ W  B  A]` | `SignLogComplete2752.issued_signing_and_verify` | — | — | — | — | — | `∃ (Salt Body : Type) (fuel slots : ℕ) (wire : Issued.Wire images2752.sizes.signature Salt Body) (query : Message → Salt → Query) (accepts : Hash → Message → PublicKey → Body → BitVec 256 → Prop), (∀ h sk m pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk → Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) fuel slots) ∧ (∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk))` |
| `CERT.2.4` | `[ W  B  A]` | `SignLogMarkTail2752.target_stages_has_rows` | — | — | — | — | — | `∀ sk m μ, SignerLog.Scan.TargetStages.HasRows sk m μ` |
| `CERT.2.5` | `[ W  B  A]` | `SignLogMarkTail2752.target_stages_actual_cover` | — | — | — | — | — | `∀ sk m, SignerLog.Scan.TargetStages.ActualCover sk m` |
| `CERT.3` | `[ W  B  A]` | `SignAdaptiveMoment.images2752_compressionBudgets_iff` | `CERT.3.1`, `CERT.3.2` | — | — | — | — | `Alias29.U2752.images2752.CompressionBudgets` |
| `CERT.3.1` | `[ W  B  A]` | `KeygenAdaptiveMoment.images2752_keygen_compression_moment` | `CERT.3.1.1`, `CERT.3.1.2` | — | — | — | — | `∀ sk : SecretKey, Adaptive.price (blockRate BUDGET_KEYGEN) (images2752.run .keygen sk) (fun _ _ => 1) ∅ ≤ (2 : ℝ)^16` |
| `CERT.3.1.1` | `[ W  B  A]` | `KeygenTreeMoment.keygen_local_path` | `CERT.2.1` | — | — | — | — | `∀ sk : SecretKey, ∃ b d, b.bound < CYCLE_LIMIT ∧ Keygen.Local images2752 b d sk` |
| `CERT.3.1.2` | `[ W  B  A]` | `KeygenAdaptiveMoment.keygen_price_le_2_16` | `CERT.3.1.1` | — | — | — | — | `∀ sk : SecretKey, Keygen.Local images2752 b d sk → Adaptive.price (blockRate BUDGET_KEYGEN) (images2752.run .keygen sk) (fun _ _ => 1) ∅ ≤ (2 : ℝ)^16` |
| `CERT.3.2` | `[ W  B  A]` | `SignLogCapMoment2752.images2752_sign_compression_moment` | `CERT.3.2.1`, `CERT.3.2.2`, `CERT.3.2.3`, `CERT.3.2.4`, `CERT.3.2.5`, `CERT.3.2.6` | `neon-1` | — | — | — | `∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16` |
| `CERT.3.2.1` | `[xW  B  A]` | `SignLogCapMoment2752.continuation_room_and_rate` | — | `neon-1` | `1f6708cf69` | — | — | `(20324 : ℝ) ≤ value2752 ∧ lower_rate ∧ tree_rate (census 7.8.1-7.8.2)` |
| `CERT.3.2.2` | `[xW  B  A]` | `SignLogCapMomentSetup2752.setup_of_builder_scan` | `CERT.3.2.1` | `neon-1` | `1f6708cf69` | — | — | `Signing trace block count setup: compBlocks_eq_listBlocks, setup_of_builder_scan, terminal_of_guard, frozen_of_segments (census 7.8.3, C1 fixed)` |
| `CERT.3.2.3` | `[xW  B  A]` | `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` | `CERT.3.2.2` | `neon-1` | `1f6708cf69` | — | — | `Stage recurrence fiber law, width_affine_cap, ownerCost/ht0/ht1_sheetInner, skip_of_unread (census 7.8.5 / 7.8.5.5, C2 fixed)` |
| `CERT.3.2.4` | `[xW  B  A]` | `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` | `CERT.3.2.2` | `neon-1` | `1f6708cf69` | — | — | `Transcript conditioning: scan_not_mem_before, expect_fiber_unread, fiber_skip_le, fiber_fresh_le (census 7.8.5.6*)` |
| `CERT.3.2.5` | `[xW  B  A]` | `SignLogCapMomentReplay2752.shared_of_unread` | `CERT.3.2.3`, `CERT.3.2.4` | `neon-1` | `1f6708cf69` | — | — | `Replay stratum witness and shared_of_unread moment transfer (census 7.8.6, C3 fixed)` |
| `CERT.3.2.6` | `[ W  B  A]` | `SignLogCapMomentFlow2752.sign_price_le_2_16` | `CERT.3.2.1`, `CERT.3.2.2`, `CERT.3.2.3`, `CERT.3.2.4`, `CERT.3.2.5` | `neon-1` | — | — | — | `Assemble ∀ sk, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16 from Setup, StageLaws, Transcript, and Replay` |
| `CERT.4` | `[xW  B  A]` | `SignLogAdmission2752.images2752_verification_cycles` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.VerificationCycles C` |
| `CERT.5` | `[xW  B  A]` | `SignLogAdmission2752.images2752_verification_cycle_limit` | — | `main` | `392d492523` | — | — | `C <= Alias29.U2752.images2752.sizes.signature * ShrincsGolf.VERIFICATION_CYCLES_PER_BYTE` |
| `CERT.6` | `[xW  B  A]` | `SignLogAdmission2752.images2752_verification_compression_limit` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.VerificationCompressionLimit` |
| `CERT.7` | `[xW  B  A]` | `Uniform2752FinalAssembly2752.images2752_security_of_inputs` | `R.1`, `R.2`, `R.3`, `R.4`, `R.5`, `R.6`, `R.7`, `R.8`, `R.9`, `R.10`, `R.11`, `R.12`, `R.13`, `R.14`, `L.1`, `L.2`, `L.3`, `L.4`, `H.1`, `H.2`, `H.3`, `H.4`, `S.1`, `S.2`, `S.3` | `primary` | `8b0dacbaa7` | — | — | `Alias29.U2752.images2752.Security` |
| `CERT.8` | `[ W  B  A]` | `SignLogCapTotalTermination2752.termination_of_walk` | `CERT.8.1`, `CERT.8.2`, `CERT.8.3` | `opus-b1` | — | — | — | `Alias29.U2752.images2752.Termination` |
| `CERT.8.1` | `[xW  B  A]` | `SignLogCapComplete2752.keygen_termination` | — | `main` | `392d492523` | — | — | `∀ h sk, (evalWithAnswerFn h (images2752.run .keygen sk)).cycles < CYCLE_LIMIT` |
| `CERT.8.2` | `[ W  B  A]` | `SignLogCapTotalTermination2752.walk_at_top_and_key` | `CERT.8.2.1`, `CERT.8.2.2`, `CERT.8.2.3`, `CERT.8.2.4` | `opus-b1` | — | — | — | `KeyEvidence images2752 A ∧ (∀ h x, WalkAtTop h x) (census 7.7)` |
| `CERT.8.2.1` | `[ W  B  A]` | `Top2752KeygenTie.keyEvidence` | `CERT.2.1` | — | — | — | — | `KeyEvidence images2752 A (census 7.7.1)` |
| `CERT.8.2.2` | `[xW  B  A]` | `SignLogCapWalkOfferLeft2752.holds_spend_and_offer_budget` | — | `opus-b1` | `aae1cf0410` | — | — | `Owner walk potential: Holds H (left H x) x, holds_initial, holds_spend, and callback budget premises of paid_edge (census 7.7.3.3.2.1, built at aae1cf0410)` |
| `CERT.8.2.3` | `[ W  B  A]` | `SignLogCapWalkLive2752.owner_walk_live_invariant` | — | `carbon-3` | — | — | — | `Owner walk Live state preservation across cursor, save, and resume transitions (census 7.7.3.3.2.2)` |
| `CERT.8.2.4` | `[ W  B  A]` | `SignLogCapWalkEdges2752.owner_walk_local_edges` | `CERT.8.2.2`, `CERT.8.2.3` | `opus-b1` | — | — | — | `Local paid_edge transitions feeding OwnerWalk.walk_of_edges for every slot (census 7.7.3.3.2.3; includes Bundle H capwalk 8.1.2.1.1.8)` |
| `CERT.8.3` | `[xW  B  A]` | `SignLogCapComplete2752.verify_termination` | — | `main` | `392d492523` | — | — | `∀ h x, (evalWithAnswerFn h (images2752.run .verify x)).cycles < CYCLE_LIMIT` |
| `S.1` | `[xW  B  A]` | `Alias29CachedRows.cached_rows_and_integer_step` | — | `neon-3` | `8b0dacbaa7` | — | — | `Alias29CachedRows / Alias29Eval* / Alias29IntegerBase feeding Alias29IntegerStep in SecurityClose2752` |
| `S.2` | `[xW  B  A]` | `Uniform2754ReplayVerified15.load_15_to_21_split` | — | `neon-3` | `8b0dacbaa7` | — | — | `Split Uniform2754Load15..21{Defs,Sizes,Join,Stage1..10} feeding Uniform2754ReplayVerified15..21` |
| `S.3` | `[xW  B  A]` | `ShrinkTrim2752.trim_block_tree_folded` | — | `neon-3` | `cf50b76c7c` | — | — | `TrimBlockTree: 525 wrapper modules folded into 15 passZip/answerZip modules (-1.38 MB raw, -510 mods)` |
| `R.1` | `[xW  B  A]` | `SignLogInstalledGridScope2752.scope_log` | — | `neon-2` | `6d3d379e0c` | — | — | `logDomain a ⊆ PopulationScope.domain a Q (census 1.1.1.3)` |
| `R.2` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_ft` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk t x, UpperFacts (Ut₀ (paidFocusedCalls hb) ρ sk) t x 3 (census 1.1.1.5)` |
| `R.3` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_fs` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk s x, UpperFacts (Us₀ (paidFocusedCalls hb) ρ sk) s x 2 (census 1.1.1.6)` |
| `R.4` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_fb` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk b x, UpperFacts (Ub₀ (paidFocusedCalls hb) ρ sk) b x 1 (census 1.1.1.7)` |
| `R.5` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_fo` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk p x, OwnerFacts (Uo₀ (paidFocusedCalls hb) ρ sk) p x (census 1.1.1.8)` |
| `R.6` | `[xW  B  A]` | `Uniform2752ReaderInputs2752.reader_rows` | — | `neon-2` | `6d3d379e0c` | — | — | `RowsPremise D (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.9)` |
| `R.7` | `[ W  B  A]` | `Uniform2752ReaderLogRecord.reader_factors` | — | — | — | — | — | `RowFactors (D := D) κ (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.10)` |
| `R.8` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_T` | `R.13.2` | `neon-2` | `6d3d379e0c` | — | — | `Tags (RawTable × Experiment.Seed D) Z for concrete selector sel (census 1.1.1.11a)` |
| `R.9` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_rep` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `T.Represents (avgKeys nu (Experiment.original D)) (census 1.1.1.11b)` |
| `R.10` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_hu` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) (census 1.1.1.11c)` |
| `R.11` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_full` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → 0 < T.mass k → T.live k (census 1.1.1.11d)` |
| `R.12` | `[ W  B  A]` | `Uniform2752ReaderInputs2752.TagLeafProjection.panels` | `R.8`, `R.13.2` | `carbon-3` | — | — | — | `Concrete TagLeafProjection (carry, coins, pk, desk) producing panels : T.B → PhysicalTag SignerLog.sub.sizes Empty (census 1.1.1.12)` |
| `R.13` | `[xW  B  A]` | `Uniform2752ReaderInputs2752.boundsOpenOfInputs` | `R.13.1`, `R.13.2`, `R.13.3`, `R.13.4`, `R.13.5`, `R.13.6`, `R.13.7` | `neon-2` | `6d3d379e0c` | — | — | `∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q panels b₀) hu Usable X fee η (census 1.1.1.13)` |
| `R.13.1` | `[xW  B  A]` | `ReaderConcretePopulation2752.ConcretePopulationSpec.count` | `R.9`, `R.13.2` | `neon-2` | `6d3d379e0c` | — | — | `(Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) = lostMass F T * Fintype.card (S.P.space (Q - 6)) (census 1.1.1.13.1)` |
| `R.13.2` | `[ W  B  A]` | `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` | `R.13.2.1`, `R.13.2.2` | `carbon-3` | — | — | — | `Concrete selector sel = coinPosDraw × sfDraw, posterior kernel K, Φ_S same' (Eqs. 1-2), tagRow/obsHead, idle, and exact rowCount (census 1.1.1.13.2, K1-K2)` |
| `R.13.2.1` | `[xW  B  A]` | `ReaderConcreteKernel2752.prodDraw_and_liftedPerm2752` | — | `carbon-3` | `6d3d379e0c` | — | — | `Concrete selector prodDraw, liftedPerm2752, idle_of_perm, rowCount_card_of_perm, and DecodedKernel.fiberEquiv (K0-K2)` |
| `R.13.2.2` | `[ W  B  A]` | `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` | `R.13.2.1` | `carbon-3` | — | — | — | `Concrete posterior kernel K, Φ_S same' (Eqs. 1-2), tagRow_fresh, and obsHead_fresh instantiating ConcretePopulationSpec` |
| `R.13.3` | `[ W  B  A]` | `ReaderSourceObservation2752.localPay_of_suffix_bill` | `R.12`, `R.13.2`, `R.13.5` | `carbon-2` | — | — | — | `Per-copy fee/η bounds (hfee, hη, idle) discharging BoundsOpenHypotheses.localPay via suffix_bill` |
| `R.13.4` | `[ W  B  A]` | `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` | `R.13.4.1`, `R.13.4.2` | `carbon-2` | — | — | — | `IssuedEvidence on shared S.back (4.5) lifted to exact BoundsOpenHypotheses.agreeStep via OnDraw + scopeWalk (census 1.1.1.13.4.8)` |
| `R.13.4.1` | `[xW  B  A]` | `Uniform2752ReaderAgreeStep2752.agreeStep_of_issued_bridge` | `R.13.2`, `R.14.2` | `neon-2` | `6d3d379e0c` | — | — | `Exact BoundsOpenHypotheses.agreeStep from IssuedEvidence via SignedRow.grid, scopeWalk, and Match.issue_advance (D1/D3/D4)` |
| `R.13.4.2` | `[ W  B  A]` | `ReaderRemaining45_2752.issued_evidence_on_back` | `R.13.2`, `R.14.2` | `carbon-2` | — | — | — | `Catch C1 r.accepted digest fix + paidSplit MaskExcludes + ProducedAgreement on Receipt.Traced giving IssuedEvidence on S.back (census 4.5.8)` |
| `R.13.5` | `[ W  B  A]` | `Uniform2752ReaderInputs2752.grid_walk_fits_launch` | `R.13.5.1`, `R.13.5.2` | `carbon-2` | — | — | — | `Concrete GD pinned to S.B (hΔ, hgate, hAct), Keep, Active, Fits, hX, fits, hIL, so, signal (census 4.4 / 4.5)` |
| `R.13.5.1` | `[ W  B  A]` | `ReaderRemaining44_2752.r6_classifier_and_joinTape_coupling` | `R.13.4`, `R.14.2` | `carbon-2` | — | — | — | `8-kind R6 classifier + joinTape_tail/accepted coupling + countedPopulation/drawCharge_at on S.B (census 4.4.8)` |
| `R.13.5.2` | `[ W  B  A]` | `ReaderRemaining44_2752.concrete_gd_fits_and_signal` | `R.13.5.1` | `carbon-2` | — | — | — | `Concrete GD pinned to S.B (hΔ, hgate, hAct), Keep, Active, Fits, hX, fits, hIL, so, signal (census 4.4)` |
| `R.13.6` | `[ W  B  A]` | `ReaderRowCharges2752.grid_hit_and_budget` | `R.13.6.1`, `R.13.6.2` | `neon-1` | — | — | — | `HitDQ/HitMid/HitUp/J bounds (hD0, hM, hA, hJ), mass transfer (eD, eM, eA, 9.5), and pointwise budget <= fee (4.7, 1.1.1.13.7)` |
| `R.13.6.1` | `[ W  B  A]` | `ReaderRowCharges2752.hit_dq_mid_up_j_bounds` | `R.13.5`, `R.14.2` | `neon-1` | — | — | — | `HitDQ, HitMid, HitUp, and J bounds (hD0, hM, hA, hJ) on concrete GD (census 4.7)` |
| `R.13.6.2` | `[ W  B  A]` | `ReaderRowCharges2752.mass_transfer_and_pointwise_budget` | `R.13.6.1` | `neon-1` | — | — | — | `Mass transfer (eD, eM, eA, 9.5) and pointwise row budget <= fee (census 1.1.1.13.7; includes Bundle H reader rows)` |
| `R.13.7` | `[ W  B  A]` | `Uniform2752NonceInstalledPopulation2752.grid_population_residuals` | `R.13.1`, `R.13.4`, `R.13.6`, `R.14.2` | `neon-2` | — | — | — | `Population bounds hI_pop, hKb, hL_pop via scannedPopulation_at_back on shared S.back and S.readout (census 1.1.1.13.5, 5.1)` |
| `R.14` | `[xW  B  A]` | `ReaderConcretePopulation2752.ConcretePopulationSpec.transfer` | `R.1`, `R.9`, `R.14.1`, `R.14.2`, `CERT.2` | `neon-2` | `6d3d379e0c` | — | — | `logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q)) (census 1.1.1.14)` |
| `R.14.1` | `[ W  B  A]` | `ReaderMenuMaskStable2752.concrete_columnLaw` | `R.13.2` | `carbon-3` | — | — | — | `7-layer liveCount stability on DirectData/directRows feeding columnLaw_of_fiber_shift (K3)` |
| `R.14.2` | `[xW  B  A]` | `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` | `R.9`, `R.13.2`, `R.14.1` | `neon-2` | `6d3d379e0c` | — | — | `SignedRow.Room via liftedRoom_of_columnLaw and unified S.back giving BOTH Physical and PoolReadout (K3-K4, D5)` |
| `L.1` | `[xW  B  A]` | `SourceLowBridge2752.low_rows_of_final` | `L.1.1` | `neon-2` | `4a495fcaa1` | — | — | `CommonPairRows (census 6.1.1; via finalCertificate = true)` |
| `L.1.1` | `[xW  B  A]` | `SourceLowBridge2752.finalCertificate_of_rows` | `L.1.1.1`, `L.1.1.2`, `L.1.1.3` | `neon-2` | `4a495fcaa1` | — | — | `finalCertificate = true from per-load finalRow t = true for all t : Fin 28` |
| `L.1.1.1` | `[ W  B  A]` | `SourceLowLoad06_2752.finalRow_loads_00_09` | — | — | — | — | — | `∀ t : Fin 28, t.val < 10 → finalRow t = true (Load06 probe written at 4a495fcaa1)` |
| `L.1.1.2` | `[ W  B  A]` | `SourceLowLoad10_2752.finalRow_loads_10_19` | — | — | — | — | — | `∀ t : Fin 28, 10 ≤ t.val ∧ t.val < 20 → finalRow t = true` |
| `L.1.1.3` | `[ W  B  A]` | `SourceLowLoad20_2752.finalRow_loads_20_27` | — | — | — | — | — | `∀ t : Fin 28, 20 ≤ t.val → finalRow t = true` |
| `L.2` | `[xW  B  A]` | `SourceLowBridge2752.low_terminal_of_final` | `L.1.1` | `neon-2` | `4a495fcaa1` | — | — | `dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 (census 6.1.2-6.1.4; via finalCertificate = true)` |
| `L.3` | `[ W  B  A]` | `Uniform2752InteriorParamIntegrated.interior_joint_bound` | `L.3.1`, `L.3.2`, `L.3.3`, `L.3.4` | `carbon-2` | — | — | — | `2^20 * Physical.totalCost Physical.exactRows ≤ 2530580843 (census 6.2)` |
| `L.3.1` | `[xW  B  A]` | `Uniform2752InteriorQuotedAssembly.quoted_slices_75` | — | `neon-2` | `7b82f55c1e` | — | — | `SourceCheck.slices via QuotedSpec.toQuoted (SortedStrings, ZeroSlice, SweepGeometry, TapePrice) on all 75 pairs (census 6.2.2.5)` |
| `L.3.2` | `[ W  B  A]` | `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` | `L.3.3` | `carbon-2` | — | — | — | `SourceCheck.first/other PhysicalDate and M13-M16 canonical jointLedgers closure (census 6.2.2.6, 6.2.2.12-13)` |
| `L.3.3` | `[xW  B  A]` | `Uniform2752InteriorJointNontripleCatalog.firstNontriple` | `L.3.3.1`, `L.3.3.2`, `L.3.3.3`, `L.3.3.4` | `opus-b1` | `bd3ad22891` | — | — | `First nontriple column bill bound from ConcreteLayout, HRefLevels, and Catalog.grid_bill (opus-b1-joint-staged)` |
| `L.3.3.1` | `[xW  B  A]` | `Uniform2752InteriorJointConcreteLayout.firstRank_and_encoding` | — | `opus-b1` | `bd3ad22891` | — | — | `Rank-tagged first-root sites (LargeIdx, SmallIdx), firstRank, and small-marker Encoding` |
| `L.3.3.2` | `[xW  B  A]` | `Uniform2752InteriorJointHRefLevels.hrefPrices_bill_le` | `L.3.3.1` | `opus-b1` | `bd3ad22891` | — | — | `For q ≤ 28, column bill over i ≤ q bounded by HRef via small, levels, mxOf, and hrefPrices_pay` |
| `L.3.3.3` | `[xW  B  A]` | `Uniform2752InteriorBandGridBill.grid_bill` | `L.3.3.1` | `opus-b1` | `bd3ad22891` | — | — | `Catalog.grid_bill and InteriorBandGridSweep transfer from model hypotheses to grid bill` |
| `L.3.3.4` | `[xW  B  A]` | `Uniform2752InteriorJointNontripleCatalog.classPrices_and_firstNontriple` | `L.3.3.2`, `L.3.3.3` | `opus-b1` | `bd3ad22891` | — | — | `firstClass_col_mem, classPrices, and nontriple column pricing assembling firstNontriple` |
| `L.3.4` | `[ W  B  A]` | `Uniform2752InteriorParamIntegrated.interior_exact_sum_bound` | `L.3.1`, `L.3.2` | — | — | — | — | `257 * exactSum f ≤ 572283269120 across the 75 priced pairs (census 6.2.3)` |
| `L.4` | `[xW  B  A]` | `Uniform2752LatePort.lateSum2752` | `L.4.1`, `L.4.2`, `L.4.3`, `L.4.4`, `L.4.5`, `L.4.6` | `neon-2` | `0f2ed543ee` | — | — | `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144 (census 6.3 / 6.3.2)` |
| `L.4.1` | `[xW  B  A]` | `FastEndDP2752.fast_end_dp` | — | `neon-3` | `c37f12d4ff` | — | — | `Zero-table End book8 + List DP replacing 130 Alias29End*/NativeExtraOut* private modules` |
| `L.4.2` | `[xW  B  A]` | `Uniform2753Sides.Sides.cost_eq` | — | `neon-2` | `0f2ed543ee` | — | — | `Zero-table flat-array SidesFastDP{,1,2} replacing 28 Uniform2753SidesG01..G28 private modules` |
| `L.4.3` | `[xW  B  A]` | `Uniform2752LateDirectLow6.low_345_and_6_and_open_weighted` | `L.4.5` | `neon-2` | `0f2ed543ee` | — | — | `Zero-table LateDirectLow{,345,6} + OpenWeightedFastDP replacing 22 ChainPrefixProof private modules` |
| `L.4.4` | `[xW  B  A]` | `Uniform2752LateWeightedRankTables.late_exact_and_rank_tables` | — | `neon-2` | `0f2ed543ee` | — | — | `Zero-table LateExactPrefixAll + LateWeightedRankTables replacing 15 projected-branch private modules` |
| `L.4.5` | `[xW  B  A]` | `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` | `L.4.1` | `neon-2` | `0f2ed543ee` | — | — | `Zero-table NativeChart41Fast (audit41) + LateProfilesFastDP (shapeBound) replacing 2 micro-caches` |
| `L.4.6` | `[xW  B  A]` | `Uniform2752LateProductFastDPProof.late_product_fast_dp` | — | `neon-2` | `0f2ed543ee` | — | — | `Zero-table BoxPoly29 backward-DP (LateProductFastDPCore + FastDPProof) replacing LateProductCosts/Last/Rows/RateWords` |
| `H.1` | `[ W  B  A]` | `Uniform2752SweepBridge.heavy_sweepRetained` | `H.1.1`, `H.1.2`, `H.1.3` | `neon-1` | — | — | — | `∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 → W k (i+1) * (sweepCharge k (i+1) + prob (i+1) (fun a r => Event.regular k a r ∧ sweepAllowed (MiddleBand.physical k (i+1)) a r)) ≤ sweepTicks k (i+1) (census 3.1)` |
| `H.1.1` | `[xW  B  A]` | `Uniform2752SweepDirected.sweep_of_directed_check` | — | `neon-1` | `959493032a` | — | — | `LawBox + 2^200 pure-Nat directed 8-bracket checker over SweepDirected{16,32,64} for all 78 rows (neon-1-heavy-bytes)` |
| `H.1.2` | `[xW  B  A]` | `Uniform2752SweepTransferGraph.sweep_ready_and_transfer_graph` | — | `neon-1` | `959493032a` | — | — | `Compressed Sweep{16,32,64}Ready2752, SweepWaveBooks, and computed SweepTransferGraph DAG (neon-1-heavy-bytes)` |
| `H.1.3` | `[ W  B  A]` | `Uniform2752SweepBridge.sweep_directed_to_retained` | `H.1.1`, `H.1.2` | `neon-1` | — | — | — | `Final bridge from sweep_of_directed_check and SweepTransferGraph to HeavyInputs.sweepRetained (all 78 rows, 46 ≤ i+1)` |
| `H.2` | `[xW  B  A]` | `Uniform2752S1bAll.firstRetained_closed` | `H.2.1` | `neon-1` | `959493032a` | — | — | `∀ k i, i ∈ range 98 → live k i → i+1 < 46 → W k (i+1) * ((∑ j ∈ range 26, prob (i+1) (...)) + spillS (Event.width k) (i+1)) ≤ firstPrice k (i+1) (census 3.2; opus-b1-heavy-audit field match)` |
| `H.2.1` | `[xW  B  A]` | `Uniform2752S1bCheckLoadFast.tables_of_load` | — | `neon-1` | `959493032a` | — | — | `Factored 17 S1bLoad29..45 slabs (51 cells) + ImageStreamCodec2752 compressed S1bLoad*Data (neon-1-heavy-bytes)` |
| `H.3` | `[xW  B  A]` | `Uniform2752S1bAll.middleRetained_closed` | `H.2.1` | `neon-1` | `959493032a` | — | — | `∀ k i, i ∈ range 98 → live k i → i+1 < 46 → W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (...)) ≤ midPrice k (i+1) (census 3.3; opus-b1-heavy-audit field match)` |
| `H.4` | `[xW  B  A]` | `HeavyFinalDate2752.finalDate_closed` | `H.4.1` | `neon-1` | `959493032a` | — | — | `∀ k i, i ∈ range 98 → live k i → i+1 < 46 → ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j (census 3.4; opus-b1-heavy-audit field match)` |
| `H.4.1` | `[xW  B  A]` | `HeavyFinalSlabs0.final_slabs_0_1_2` | — | `neon-1` | `959493032a` | — | — | `HeavyFinalSlabs{0,1,2} closing 36 ≤ j < 44 for all i+1 < 46 (neon-1-heavy-bytes)` |
