# Lean Proof Checklist (`images2752.Security` & `Certificate`)

> Auto-generated from `docs/lean/checklist.toml` (`stage-i-v1`) via `python3 -B tools/checklist.py --render`.

## Summary Counts

| Bucket | Count | Meaning |
| :--- | ---: | :--- |
| **Checked** | **0** | Written (`sha`) + VM built (`job`, rc 0, no `sorryAx`) + independently audited (`SOUND`) |
| Built (awaiting audit) | 0 | Written + VM built, not yet audited `SOUND` |
| Audited (awaiting VM build) | 4 | Written + audited `SOUND`, VM job not yet recorded |
| Written (awaiting VM + audit) | 27 | Written at a recorded `sha`, neither VM-built nor audited |
| Unwritten | 28 | Not yet written (or only a premise pass-through) |
| **Total items** | **59** | Closed dependency graph rooted at `CERT` |

## Gates

| Gate | Criterion | Measured | Owner | Status |
| :--- | :--- | :--- | :--- | :---: |
| `GATE.size` | Packaged submission tarball <= 33,554,432 B (32.000 MiB) | int3 28.262 MiB (pack2752 v4); full-scope central 34.09 MiB (+2.09 MiB gap) | `neon-3` | **FAIL** |
| `GATE.files` | Packaged submission file count <= 1,000 files | 493 / 1,000 entries on int3 (pack2752 v4) | `neon-3` | **PASS** |
| `GATE.time` | Full Linux VM lake build wall time within venue budget | Low.late +55..130 s est; full-scope pending full assembly build | `primary` | **PENDING** |
| `GATE.memory` | Peak Linux VM RSS < 24 GiB total and < 14 GiB per single child | memsplit3 queued; Low.late standalone < 1.6 GiB/child est | `primary` | **PENDING** |
| `GATE.axioms` | Zero sorryAx, zero forbidden keywords (incl. comments), only standard axioms (propext, Classical.choice, Quot.sound) | Checked per-branch; final full-closure audit pending | `opus-b1` | **PENDING** |

## Dependency Tree

- [ ] **`CERT`** [ W  B  A] `Uniform2752Certificate2752.images2752_certificate` (owner: `primary`)
  - [ ] **`CERT.1`** [xW  B  A] `Images2752.images2752_admission` (owner: `main`)
  - [ ] **`CERT.2`** [ W  B  A] `SignLogComplete2752.images2752_completeness` (owner: `unassigned`)
    - [ ] **`CERT.2.1`** [ W  B  A] `SignLogComplete2752.keygen_failure_bound` (owner: `unassigned`)
    - [ ] **`CERT.2.2`** [ W  B  A] `SignLogCompleteRows2752.sign_failure_bound` (owner: `unassigned`)
  - [ ] **`CERT.3`** [ W  B  A] `SignAdaptiveMoment.images2752_compression_budgets` (owner: `unassigned`)
    - [ ] **`CERT.3.1`** [ W  B  A] `SignAdaptiveMoment.keygen_compression_moment` (owner: `unassigned`)
    - [ ] **`CERT.3.2`** [ W  B  A] `SignLogCapMoment2752.sign_compression_moment` (owner: `neon-1`)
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
    - [ ] **`R.7`** [ W  B  A] `Uniform2752ReaderLogRecord.reader_factors` (owner: `unassigned`)
    - [ ] **`R.8`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_T` (owner: `neon-2`)
      - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`)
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
          - [ ] **`R.13.4`** [ W  B  A] `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` (owner: `carbon-2`)
            - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
            - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`)
              - [ ] **`R.9`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_rep` (owner: `neon-2`) *(see above)*
              - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
              - [ ] **`R.14.1`** [ W  B  A] `ReaderMenuMaskStable2752.concrete_columnLaw` (owner: `carbon-3`)
                - [ ] **`R.13.2`** [ W  B  A] `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` (owner: `carbon-3`) *(see above)*
          - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`) *(see above)*
      - [ ] **`R.13.4`** [ W  B  A] `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` (owner: `carbon-2`) *(see above)*
      - [ ] **`R.13.5`** [ W  B  A] `Uniform2752ReaderInputs2752.grid_walk_fits_launch` (owner: `carbon-2`) *(see above)*
      - [ ] **`R.13.6`** [ W  B  A] `ReaderRowCharges2752.grid_hit_and_budget` (owner: `neon-1`)
        - [ ] **`R.13.5`** [ W  B  A] `Uniform2752ReaderInputs2752.grid_walk_fits_launch` (owner: `carbon-2`) *(see above)*
        - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`) *(see above)*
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
      - [ ] **`CERT.2`** [ W  B  A] `SignLogComplete2752.images2752_completeness` (owner: `unassigned`) *(see above)*
    - [ ] **`L.1`** [ W  B  A] `Uniform2752RetainAssembly.common_pair_rows` (owner: `amine`)
      - [ ] **`L.1.1`** [ W  B  A] `Uniform2752PairedLow.paired_low_profiles` (owner: `amine`)
      - [ ] **`L.1.2`** [ W  B  A] `Uniform2752RetainAssembly.common_pair_rows_of_profiles` (owner: `amine`)
        - [ ] **`L.1.1`** [ W  B  A] `Uniform2752PairedLow.paired_low_profiles` (owner: `amine`) *(see above)*
    - [ ] **`L.2`** [ W  B  A] `Uniform2752RetainAssembly.natural_deck_duty_price` (owner: `unassigned`)
      - [ ] **`L.2.1`** [ W  B  A] `Uniform2752RetainAssembly.natural_deck_cell_bounds` (owner: `unassigned`)
      - [ ] **`L.2.2`** [ W  B  A] `Uniform2752RetainAssembly.natural_deck_sum_check` (owner: `unassigned`)
        - [ ] **`L.2.1`** [ W  B  A] `Uniform2752RetainAssembly.natural_deck_cell_bounds` (owner: `unassigned`) *(see above)*
    - [ ] **`L.3`** [ W  B  A] `Uniform2752InteriorParamIntegrated.interior_joint_bound` (owner: `carbon-2`)
      - [ ] **`L.3.1`** [ W  B  A] `Uniform2752InteriorQuotedAssembly.quoted_slices_75` (owner: `neon-2`)
      - [ ] **`L.3.2`** [ W  B  A] `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` (owner: `carbon-2`)
      - [ ] **`L.3.3`** [ W  B  A] `Uniform2752InteriorParamIntegrated.interior_exact_sum_bound` (owner: `unassigned`)
    - [ ] **`L.4`** [xW  B  A] `Uniform2752LatePort.lateSum2752` (owner: `neon-2`)
      - [ ] **`L.4.1`** [xW  B  A] `FastEndDP2752.fast_end_dp` (owner: `neon-3`)
      - [ ] **`L.4.2`** [xW  B  A] `Uniform2753Sides.Sides.cost_eq` (owner: `neon-2`)
      - [ ] **`L.4.3`** [xW  B  A] `Uniform2752LateDirectLow6.low_345_and_6_and_open_weighted` (owner: `neon-2`)
        - [ ] **`L.4.5`** [xW  B  A] `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` (owner: `neon-2`)
          - [ ] **`L.4.1`** [xW  B  A] `FastEndDP2752.fast_end_dp` (owner: `neon-3`) *(see above)*
      - [ ] **`L.4.4`** [xW  B  A] `Uniform2752LateWeightedRankTables.late_exact_and_rank_tables` (owner: `neon-2`)
      - [ ] **`L.4.5`** [xW  B  A] `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` (owner: `neon-2`) *(see above)*
    - [ ] **`H.1`** [xW  B  A] `Uniform2752LargeRetained.heavy_sweepRetained` (owner: `opus-g1`)
    - [ ] **`H.2`** [xW  B  A] `Uniform2752LargeRetained.heavy_firstRetained` (owner: `opus-g1`)
    - [ ] **`H.3`** [xW  B  A] `Uniform2752LargeRetained.heavy_middleRetained` (owner: `opus-g1`)
    - [ ] **`H.4`** [xW  B  A] `Uniform2752LargeRetained.heavy_finalDate` (owner: `opus-g1`)
  - [ ] **`CERT.8`** [ W  B  A] `SignLogCapComplete2752.images2752_termination` (owner: `opus-b1`)
    - [ ] **`CERT.8.1`** [xW  B  A] `SignLogCapComplete2752.keygen_termination` (owner: `main`)
    - [ ] **`CERT.8.2`** [ W  B  A] `SignLogCapComplete2752.sign_termination` (owner: `opus-b1`)
    - [ ] **`CERT.8.3`** [xW  B  A] `SignLogCapComplete2752.verify_termination` (owner: `main`)

## Full Item Table

| ID | Boxes | Module.Theorem | Premises | Owner | SHA | Job | Auditor / Verdict | Statement |
| :--- | :---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `CERT` | `[ W  B  A]` | `Uniform2752Certificate2752.images2752_certificate` | `CERT.1`, `CERT.2`, `CERT.3`, `CERT.4`, `CERT.5`, `CERT.6`, `CERT.7`, `CERT.8` | `primary` | — | — | — | `∃ C, ShrincsGolf.Certificate Alias29.U2752.images2752 C` |
| `CERT.1` | `[xW  B  A]` | `Images2752.images2752_admission` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.Admission` |
| `CERT.2` | `[ W  B  A]` | `SignLogComplete2752.images2752_completeness` | `CERT.2.1`, `CERT.2.2` | `unassigned` | — | — | — | `Alias29.U2752.images2752.Completeness` |
| `CERT.2.1` | `[ W  B  A]` | `SignLogComplete2752.keygen_failure_bound` | — | `unassigned` | — | — | — | `Keygen failure probability eK bounded so eK + 2^256 * eT <= ShrincsGolf.FAILURE` |
| `CERT.2.2` | `[ W  B  A]` | `SignLogCompleteRows2752.sign_failure_bound` | — | `unassigned` | — | — | — | `Per-message signing failure probability eT bounded across all messages for fixed sk` |
| `CERT.3` | `[ W  B  A]` | `SignAdaptiveMoment.images2752_compression_budgets` | `CERT.3.1`, `CERT.3.2` | `unassigned` | — | — | — | `Alias29.U2752.images2752.CompressionBudgets` |
| `CERT.3.1` | `[ W  B  A]` | `SignAdaptiveMoment.keygen_compression_moment` | — | `unassigned` | — | — | — | `Honest keygen exponential compression moment E[2^(16 * N_keygen / BUDGET_keygen)] <= 2^16` |
| `CERT.3.2` | `[ W  B  A]` | `SignLogCapMoment2752.sign_compression_moment` | — | `neon-1` | — | — | — | `Honest signing exponential compression moment E[2^(16 * N_sign / BUDGET_sign)] <= 2^16 (census 7.8)` |
| `CERT.4` | `[xW  B  A]` | `SignLogAdmission2752.images2752_verification_cycles` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.VerificationCycles C` |
| `CERT.5` | `[xW  B  A]` | `SignLogAdmission2752.images2752_verification_cycle_limit` | — | `main` | `392d492523` | — | — | `C <= Alias29.U2752.images2752.sizes.signature * ShrincsGolf.VERIFICATION_CYCLES_PER_BYTE` |
| `CERT.6` | `[xW  B  A]` | `SignLogAdmission2752.images2752_verification_compression_limit` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.VerificationCompressionLimit` |
| `CERT.7` | `[xW  B  A]` | `Uniform2752FinalAssembly2752.images2752_security_of_inputs` | `R.1`, `R.2`, `R.3`, `R.4`, `R.5`, `R.6`, `R.7`, `R.8`, `R.9`, `R.10`, `R.11`, `R.12`, `R.13`, `R.14`, `L.1`, `L.2`, `L.3`, `L.4`, `H.1`, `H.2`, `H.3`, `H.4` | `primary` | `8b0dacbaa7` | — | — | `Alias29.U2752.images2752.Security` |
| `CERT.8` | `[ W  B  A]` | `SignLogCapComplete2752.images2752_termination` | `CERT.8.1`, `CERT.8.2`, `CERT.8.3` | `opus-b1` | — | — | — | `Alias29.U2752.images2752.Termination` |
| `CERT.8.1` | `[xW  B  A]` | `SignLogCapComplete2752.keygen_termination` | — | `main` | `392d492523` | — | — | `∀ h sk, (evalWithAnswerFn h (images2752.run .keygen sk)).cycles < CYCLE_LIMIT` |
| `CERT.8.2` | `[ W  B  A]` | `SignLogCapComplete2752.sign_termination` | — | `opus-b1` | — | — | — | `∀ h x, (evalWithAnswerFn h (images2752.run .sign x)).cycles < CYCLE_LIMIT (census 7.7)` |
| `CERT.8.3` | `[xW  B  A]` | `SignLogCapComplete2752.verify_termination` | — | `main` | `392d492523` | — | — | `∀ h x, (evalWithAnswerFn h (images2752.run .verify x)).cycles < CYCLE_LIMIT` |
| `R.1` | `[xW  B  A]` | `SignLogInstalledGridScope2752.scope_log` | — | `neon-2` | `6d3d379e0c` | — | — | `logDomain a ⊆ PopulationScope.domain a Q (census 1.1.1.3)` |
| `R.2` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_ft` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk t x, UpperFacts (Ut₀ (paidFocusedCalls hb) ρ sk) t x 3 (census 1.1.1.5)` |
| `R.3` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_fs` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk s x, UpperFacts (Us₀ (paidFocusedCalls hb) ρ sk) s x 2 (census 1.1.1.6)` |
| `R.4` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_fb` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk b x, UpperFacts (Ub₀ (paidFocusedCalls hb) ρ sk) b x 1 (census 1.1.1.7)` |
| `R.5` | `[xW  B xA]` | `ReaderPaidCylinder2752.reader_fo` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk p x, OwnerFacts (Uo₀ (paidFocusedCalls hb) ρ sk) p x (census 1.1.1.8)` |
| `R.6` | `[xW  B  A]` | `Uniform2752ReaderInputs2752.reader_rows` | — | `neon-2` | `6d3d379e0c` | — | — | `RowsPremise D (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.9)` |
| `R.7` | `[ W  B  A]` | `Uniform2752ReaderLogRecord.reader_factors` | — | `unassigned` | — | — | — | `RowFactors (D := D) κ (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.10)` |
| `R.8` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_T` | `R.13.2` | `neon-2` | `6d3d379e0c` | — | — | `Tags (RawTable × Experiment.Seed D) Z for concrete selector sel (census 1.1.1.11a)` |
| `R.9` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_rep` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `T.Represents (avgKeys nu (Experiment.original D)) (census 1.1.1.11b)` |
| `R.10` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_hu` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) (census 1.1.1.11c)` |
| `R.11` | `[xW  B  A]` | `ReaderForwardLeaves2752.tagInputs2752_full` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → 0 < T.mass k → T.live k (census 1.1.1.11d)` |
| `R.12` | `[ W  B  A]` | `Uniform2752ReaderInputs2752.TagLeafProjection.panels` | `R.8`, `R.13.2` | `carbon-3` | — | — | — | `Concrete TagLeafProjection (carry, coins, pk, desk) producing panels : T.B → PhysicalTag SignerLog.sub.sizes Empty (census 1.1.1.12)` |
| `R.13` | `[xW  B  A]` | `Uniform2752ReaderInputs2752.boundsOpenOfInputs` | `R.13.1`, `R.13.2`, `R.13.3`, `R.13.4`, `R.13.5`, `R.13.6`, `R.13.7` | `neon-2` | `6d3d379e0c` | — | — | `∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q panels b₀) hu Usable X fee η (census 1.1.1.13)` |
| `R.13.1` | `[xW  B  A]` | `ReaderConcretePopulation2752.ConcretePopulationSpec.count` | `R.9`, `R.13.2` | `neon-2` | `6d3d379e0c` | — | — | `(Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) = lostMass F T * Fintype.card (S.P.space (Q - 6)) (census 1.1.1.13.1)` |
| `R.13.2` | `[ W  B  A]` | `ReaderConcreteKernel2752.concrete_kernel_and_rowCount` | — | `carbon-3` | — | — | — | `Concrete selector sel = coinPosDraw × sfDraw, posterior kernel K, Φ_S same' (Eqs. 1-2), tagRow/obsHead, idle, and exact rowCount (census 1.1.1.13.2, K1-K2)` |
| `R.13.3` | `[ W  B  A]` | `ReaderSourceObservation2752.localPay_of_suffix_bill` | `R.12`, `R.13.2`, `R.13.5` | `carbon-2` | — | — | — | `Per-copy fee/η bounds (hfee, hη, idle) discharging BoundsOpenHypotheses.localPay via suffix_bill` |
| `R.13.4` | `[ W  B  A]` | `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` | `R.13.2`, `R.14.2` | `carbon-2` | — | — | — | `IssuedEvidence on shared S.back (4.5) lifted to exact BoundsOpenHypotheses.agreeStep via OnDraw + scopeWalk (census 1.1.1.13.4.8)` |
| `R.13.5` | `[ W  B  A]` | `Uniform2752ReaderInputs2752.grid_walk_fits_launch` | `R.13.4`, `R.14.2` | `carbon-2` | — | — | — | `Concrete GD pinned to S.B (hΔ, hgate, hAct), Keep, Active, Fits, hX, fits, hIL, so, signal (census 4.4 / 4.5)` |
| `R.13.6` | `[ W  B  A]` | `ReaderRowCharges2752.grid_hit_and_budget` | `R.13.5`, `R.14.2` | `neon-1` | — | — | — | `HitDQ/HitMid/HitUp/J bounds (hD0, hM, hA, hJ), mass transfer (eD, eM, eA, 9.5), and pointwise budget <= fee (4.7, 1.1.1.13.7)` |
| `R.13.7` | `[ W  B  A]` | `Uniform2752NonceInstalledPopulation2752.grid_population_residuals` | `R.13.1`, `R.13.4`, `R.13.6`, `R.14.2` | `neon-2` | — | — | — | `Population bounds hI_pop, hKb, hL_pop via scannedPopulation_at_back on shared S.back and S.readout (census 1.1.1.13.5, 5.1)` |
| `R.14` | `[xW  B  A]` | `ReaderConcretePopulation2752.ConcretePopulationSpec.transfer` | `R.1`, `R.9`, `R.14.1`, `R.14.2`, `CERT.2` | `neon-2` | `6d3d379e0c` | — | — | `logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q)) (census 1.1.1.14)` |
| `R.14.1` | `[ W  B  A]` | `ReaderMenuMaskStable2752.concrete_columnLaw` | `R.13.2` | `carbon-3` | — | — | — | `7-layer liveCount stability on DirectData/directRows feeding columnLaw_of_fiber_shift (K3)` |
| `R.14.2` | `[xW  B  A]` | `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` | `R.9`, `R.13.2`, `R.14.1` | `neon-2` | `6d3d379e0c` | — | — | `SignedRow.Room via liftedRoom_of_columnLaw and unified S.back giving BOTH Physical and PoolReadout (K3-K4, D5)` |
| `L.1` | `[ W  B  A]` | `Uniform2752RetainAssembly.common_pair_rows` | `L.1.1`, `L.1.2` | `amine` | — | — | — | `CommonPairRows (census 6.1.1)` |
| `L.1.1` | `[ W  B  A]` | `Uniform2752PairedLow.paired_low_profiles` | — | `amine` | — | — | — | `Paired low profile bounds feeding CommonPairRows` |
| `L.1.2` | `[ W  B  A]` | `Uniform2752RetainAssembly.common_pair_rows_of_profiles` | `L.1.1` | `amine` | — | — | — | `Assemble CommonPairRows from paired low profiles` |
| `L.2` | `[ W  B  A]` | `Uniform2752RetainAssembly.natural_deck_duty_price` | `L.2.1`, `L.2.2` | `unassigned` | — | — | — | `dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 (census 6.1.2–6.1.4)` |
| `L.2.1` | `[ W  B  A]` | `Uniform2752RetainAssembly.natural_deck_cell_bounds` | — | `unassigned` | — | — | — | `Per-cell duty bounds for Radius.naturalDeck gridUnit` |
| `L.2.2` | `[ W  B  A]` | `Uniform2752RetainAssembly.natural_deck_sum_check` | `L.2.1` | `unassigned` | — | — | — | `Sum check of naturalDeck cell bounds <= 117578906 / 10^6` |
| `L.3` | `[ W  B  A]` | `Uniform2752InteriorParamIntegrated.interior_joint_bound` | `L.3.1`, `L.3.2`, `L.3.3` | `carbon-2` | — | — | — | `2^20 * Physical.totalCost Physical.exactRows ≤ 2530580843 (census 6.2)` |
| `L.3.1` | `[ W  B  A]` | `Uniform2752InteriorQuotedAssembly.quoted_slices_75` | — | `neon-2` | — | — | — | `SourceCheck.slices via QuotedSpec.toQuoted (SortedStrings, ZeroSlice, SweepGeometry, TapePrice) on all 75 pairs (census 6.2.2.5)` |
| `L.3.2` | `[ W  B  A]` | `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` | — | `carbon-2` | — | — | — | `SourceCheck.first/other PhysicalDate and M13-M16 canonical jointLedgers closure (census 6.2.2.6, 6.2.2.12-13)` |
| `L.3.3` | `[ W  B  A]` | `Uniform2752InteriorParamIntegrated.interior_exact_sum_bound` | — | `unassigned` | — | — | — | `257 * exactSum f ≤ 572283269120 across the 75 priced pairs (census 6.2.3)` |
| `L.4` | `[xW  B  A]` | `Uniform2752LatePort.lateSum2752` | `L.4.1`, `L.4.2`, `L.4.3`, `L.4.4`, `L.4.5` | `neon-2` | `d82a6cc73d` | — | — | `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144 (census 6.3 / 6.3.2)` |
| `L.4.1` | `[xW  B  A]` | `FastEndDP2752.fast_end_dp` | — | `neon-3` | `c37f12d4ff` | — | — | `Zero-table End book8 + List DP replacing 130 Alias29End*/NativeExtraOut* private modules` |
| `L.4.2` | `[xW  B  A]` | `Uniform2753Sides.Sides.cost_eq` | — | `neon-2` | `d82a6cc73d` | — | — | `Zero-table flat-array SidesFastDP{,1,2} replacing 28 Uniform2753SidesG01..G28 private modules` |
| `L.4.3` | `[xW  B  A]` | `Uniform2752LateDirectLow6.low_345_and_6_and_open_weighted` | `L.4.5` | `neon-2` | `d82a6cc73d` | — | — | `Zero-table LateDirectLow{,345,6} + OpenWeightedFastDP replacing 22 ChainPrefixProof private modules` |
| `L.4.4` | `[xW  B  A]` | `Uniform2752LateWeightedRankTables.late_exact_and_rank_tables` | — | `neon-2` | `d82a6cc73d` | — | — | `Zero-table LateExactPrefixAll + LateWeightedRankTables replacing 15 projected-branch private modules` |
| `L.4.5` | `[xW  B  A]` | `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` | `L.4.1` | `neon-2` | `d82a6cc73d` | — | — | `Zero-table NativeChart41Fast (audit41) + LateProfilesFastDP (shapeBound) replacing 2 micro-caches` |
| `H.1` | `[xW  B  A]` | `Uniform2752LargeRetained.heavy_sweepRetained` | — | `opus-g1` | `0cc27f06fe` | — | — | `∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 → W k (i+1) * (sweepCharge k (i+1) + prob (i+1) (...)) ≤ sweepTicks k (i+1) (census 3.1)` |
| `H.2` | `[xW  B  A]` | `Uniform2752LargeRetained.heavy_firstRetained` | — | `opus-g1` | `0cc27f06fe` | — | — | `∀ k i, i ∈ range 98 → live k i → i+1 < 46 → W k (i+1) * ((∑ j ∈ range 26, prob ...) + spillS ...) ≤ firstPrice k (i+1) (census 3.2)` |
| `H.3` | `[xW  B  A]` | `Uniform2752LargeRetained.heavy_middleRetained` | — | `opus-g1` | `0cc27f06fe` | — | — | `∀ k i, i ∈ range 98 → live k i → i+1 < 46 → W k (i+1) * (∑ j ∈ Ico 26 36, prob ...) ≤ midPrice k (i+1) (census 3.3)` |
| `H.4` | `[xW  B  A]` | `Uniform2752LargeRetained.heavy_finalDate` | — | `opus-g1` | `0cc27f06fe` | — | — | `∀ k i, i ∈ range 98 → live k i → i+1 < 46 → ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j (census 3.4)` |
