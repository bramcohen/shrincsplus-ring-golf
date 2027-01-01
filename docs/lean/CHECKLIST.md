# Lean Proof Checklist (`images2752.Security` & `Certificate`)

> Auto-generated from `docs/lean/checklist.toml` (`stage-ii-v3`) via `python3 -B tools/checklist.py --render`.
> Active auditors: `opus-b1`, `opus-g1`, `opus-e1`, `neon-3`, `astra-w19`.

## Headline: **0 / 127 leaves checked**

Progress is counted **only over leaves** (units of work, ≤ ~1 worker-day each). Groups are for tree organization only and are checked automatically when all their descendant leaves are checked.

| Leaf Bucket | Count | Meaning |
| :--- | ---: | :--- |
| **Checked** | **0** | Written (`sha`) + VM built (`job`, rc 0, no `sorryAx`) + independently audited (`SOUND`) |
| Built (awaiting audit) | 0 | Written + VM built, not yet audited `SOUND` |
| Audited (awaiting VM build) | 41 | Written + audited `SOUND`, VM job not yet recorded |
| Written (awaiting VM + audit) | 60 | Written at a recorded `sha`, neither VM-built nor audited |
| Unwritten | 26 | Not yet written (or only a premise pass-through) |
| **Total leaves** | **127** | Organized under 34 grouping nodes rooted at `CERT` |

## Gates

| Gate | Criterion | Measured | Owner | Status |
| :--- | :--- | :--- | :--- | :---: |
| `GATE.size` | Packaged submission tarball <= 33,554,432 B (32.000 MiB) | neon-3 full-scope central 34.99 MiB at 7d3387c6bf (+2.99 MiB); TrimBlockTree cf50b76c7c (-1.38 MB raw, -510 mods) pending full-scope measurement | `neon-3` | **FAIL** |
| `GATE.files` | Packaged submission file count <= 1,000 files | 493 / 1,000 entries on int3 (pack2752 v4) | `neon-3` | **PASS** |
| `GATE.time` | Full clean Linux build <= 34,500 s wall on 2 CPUs (budget under 36,000 s cap) | RISK: latestandalone2 (0f2ed543ee) hit 3,600 s timeout on all 16 FastEndBookSlice00-15 modules; neon-2 investigating | `primary` | **FAIL** |
| `GATE.memory` | Peak <= 24 GiB for whole build with lake running 2 jobs (each module <= 11 GiB on Linux) | Per-module split and full-scope peak pending | `primary` | **PENDING** |
| `GATE.axioms` | Zero sorryAx, zero forbidden keywords (incl. comments), only standard axioms (propext, Classical.choice, Quot.sound), and skipKernelTC verified off at packaging | Checked per-branch; final full-closure and packaging skipKernelTC audit pending | `opus-b1` | **PENDING** |

## Unowned Leaves (16)

| Leaf ID | Est (d) | Module.Theorem | Statement |
| :--- | ---: | :--- | :--- |
| `CERT.2.1` | 1.00 | `Top2752KeygenTie.keygen_tie_and_budget` | `∃ b, b.bound < CYCLE_LIMIT ∧ (∀ sk, ∃ T : KeygenTie.Tie sk, KeygenTie.budgetOf T = b ∧ T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK))` |
| `CERT.2.2` | 1.00 | `Uniform2752KeyFailure.keygen_empty_root_witness` | `∀ sk, ∃ (D : Finset Query) (x : ∀ j : Site, Draw (D → BitVec 256) j), footprint (liftM (KeygenTie.plan.lost sk)) ⊆ D ∧ (∀ g, evalWithAnswerFn (extend D ∅ g) (KeygenTie.plan.tree sk) = none → EmptyRoot x g)` |
| `CERT.2.3.1` | 0.50 | `SignLogComplete2752.issued_wire_and_accepts` | `Concrete Issued.Wire images2752.sizes.signature Salt Body, query : Message → Salt → Query, and accepts predicate` |
| `CERT.2.3.2` | 1.00 | `SignLogComplete2752.issued_signing_sound` | `∀ h sk m pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk → Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) fuel slots` |
| `CERT.2.3.3` | 1.00 | `SignLogComplete2752.issued_verify_sound` | `∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk)` |
| `CERT.2.4` | 1.00 | `SignLogMarkTail2752.target_stages_has_rows` | `∀ sk m μ, SignerLog.Scan.TargetStages.HasRows sk m μ` |
| `CERT.2.5` | 1.00 | `SignLogMarkTail2752.target_stages_actual_cover` | `∀ sk m, SignerLog.Scan.TargetStages.ActualCover sk m` |
| `CERT.2.ASM` | 0.50 | `SignLogCompleteRows2752.images2752_complete_rows` | `CERT.2 assembly: Alias29.U2752.images2752.Completeness via images2752_complete_rows` |
| `CERT.3.2.K2` | 1.00 | `SignLogCapMomentWitness2752.witness_at_tree0_mark0` | `Witness holds at (tree0 sk m kv, mark0 sk kv) across each keyView class (math: carbon-3-cert-k2 Stage 1 @ 85822eb857, 75-120 LoC est; Lean unowned)` |
| `R.12` | 1.00 | `Uniform2752ReaderInputs2752.TagLeafProjection.panels` | `Concrete TagLeafProjection (carry, coins, pk, desk) producing panels : T.B → PhysicalTag SignerLog.sub.sizes Empty (census 1.1.1.12; Lean unowned)` |
| `R.13.2.1` | 0.75 | `ReaderConcreteKernel2752.prodDraw_and_liftedPerm2752` | `Concrete selector prodDraw, liftedPerm2752, idle_of_perm, rowCount_card_of_perm, and DecodedKernel.fiberEquiv (K0-K2; Lean written at 6d3d379e0c)` |
| `R.13.2.2` | 1.00 | `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` | `Concrete posterior kernel K, Φ_S same' / per-base count equality same (Eqs. 1-2, also feeding transportedTuple_eq), tagRow_fresh, and obsHead_fresh instantiating ConcretePopulationSpec (Lean unowned)` |
| `R.9.3.C` | 0.75 | `Uniform2752NonceMemberCarry.paidInactiveSuccess` | `Bundle E (9.3): PaidInactiveSuccess for offerCarry start (consumes census 5.4.3.3.7)` |
| `R.5.4.3.3.7` | 1.00 | `ReaderNormalizedStart2752.deterministic_normalized_observation` | `Build the deterministic normalized observation before installation (census 5.4.3.3.7; ReaderNormalizedStart2752 / NonceIsolated2752; unowned)` |
| `R.14.1` | 1.00 | `ReaderMenuMaskStable2752.concrete_columnLaw` | `7-layer liveCount stability on DirectData/directRows feeding columnLaw_of_fiber_shift (K3; Lean unowned)` |
| `L.3.4.1` | 1.00 | `Uniform2752InteriorPairAll75.pairBound_all_75` | `Generated 75-pair PairBound fastJointKernel cs75 certificates across all 75 priced pairs (census 6.2.3; sharding pending neon-1 probe)` |

## Tree View (Groups & Leaves)

- [ ] **`CERT`** *(group: ShrincsGolf.Certificate Alias29.U2752.images2752 (8 fields + assembly) — 0/127 leaves)*
  - [ ] **`CERT.1`** [xW  B xA] `Images2752.images2752_admission` (owner: `main`)
  - [ ] **`CERT.2`** *(group: Certificate.completeness (SignLogCompleteRows2752) — 0/8 leaves)*
    - [ ] **`CERT.2.1`** [ W  B  A] `Top2752KeygenTie.keygen_tie_and_budget` (owner: *unowned*)
    - [ ] **`CERT.2.2`** [ W  B  A] `Uniform2752KeyFailure.keygen_empty_root_witness` (owner: *unowned*)
    - [ ] **`CERT.2.3`** *(group: Issued signing and verification agreement (SignLogComplete2752) — 0/3 leaves)*
      - [ ] **`CERT.2.3.1`** [ W  B  A] `SignLogComplete2752.issued_wire_and_accepts` (owner: *unowned*)
      - [ ] **`CERT.2.3.2`** [ W  B  A] `SignLogComplete2752.issued_signing_sound` (owner: *unowned*)
      - [ ] **`CERT.2.3.3`** [ W  B  A] `SignLogComplete2752.issued_verify_sound` (owner: *unowned*)
    - [ ] **`CERT.2.4`** [ W  B  A] `SignLogMarkTail2752.target_stages_has_rows` (owner: *unowned*)
    - [ ] **`CERT.2.5`** [ W  B  A] `SignLogMarkTail2752.target_stages_actual_cover` (owner: *unowned*)
    - [ ] **`CERT.2.ASM`** [ W  B  A] `SignLogCompleteRows2752.images2752_complete_rows` (owner: *unowned*)
  - [ ] **`CERT.3`** *(group: Certificate.compressionBudgets (SignAdaptiveMoment) — 0/27 leaves)*
    - [ ] **`CERT.3.1`** *(group: Keygen compression moment (KeygenAdaptiveMoment) — 0/2 leaves)*
      - [ ] **`CERT.3.1.1`** [xW  B  A] `Top2752KeygenTieFull.tie` (owner: `main`)
      - [ ] **`CERT.3.1.2`** [xW  B  A] `Top2752KeygenTieFull.moment_2752` (owner: `main`)
    - [ ] **`CERT.3.2`** *(group: Sign compression moment (neon-1 moment78, census 7.8) — 0/24 leaves)*
      - [ ] **`CERT.3.2.1`** [xW  B xA] `SignLogCapMoment2752.continuation_room_and_rate` (owner: `neon-1`)
      - [ ] **`CERT.3.2.2`** [xW  B xA] `SignLogCapMomentSetup2752.setup_of_builder_scan` (owner: `neon-1`)
      - [ ] **`CERT.3.2.3`** [xW  B xA] `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` (owner: `neon-1`)
      - [ ] **`CERT.3.2.4`** [xW  B xA] `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` (owner: `neon-1`)
      - [ ] **`CERT.3.2.5`** [xW  B xA] `SignLogCapMomentReplay2752.shared_of_unread` (owner: `neon-1`)
      - [ ] **`CERT.3.2.6`** *(group: hfresh_w fresh quote bound (sheet15Flow bridge + hstage0..3 + coupling leaves, census 7.8.5.5.1-4 + 7.8.7) — 0/10 leaves)*
        - [ ] **`CERT.3.2.6.0`** [xW  B  A] `SignLogCapMomentFresh2752.hfresh_w_concrete` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.1`** [xW  B  A] `SignLogCapMomentFresh2752.hstage0` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.2`** [xW  B  A] `SignLogCapMomentFresh2752.hstage1` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.3`** [xW  B  A] `SignLogCapMomentFresh2752.hstage2` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.4`** [xW  B  A] `SignLogCapMomentFresh2752.hstage3` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.H`** [xW  B xA] `SignLogCapMomentCoupling2752.hhard_4stages` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.B`** [xW  B xA] `SignLogCapMomentCoupling2752.hbad` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.F`** [xW  B xA] `SignLogCapMomentCoupling2752.hfail` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.S`** [xW  B xA] `SignLogCapMomentCoupling2752.hstop` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.C`** [ W  B  A] `SignLogCapMomentCoupling2752.hcouple_4stages` (owner: `neon-1`)
      - [ ] **`CERT.3.2.7`** [ W  B  A] `SignLogCapMomentShared2752.hshared_s_prefix_price` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.CH`** [xW  B xA] `SignLogCapMomentChain2752.stage_chain_fiber` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.R`** [xW  B xA] `SignLogCapMomentReach2752.fixedSegment_reach` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.K`** [xW  B xA] `SignLogCapMomentPrefix2752.keyed_trace_wiring` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.K2`** [ W  B  A] `SignLogCapMomentWitness2752.witness_at_tree0_mark0` (owner: *unowned*)
      - [ ] **`CERT.3.2.T`** [xW  B xA] `SignLogCapMomentTrace2752.concrete_signing_trace_partition` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.8`** [xW  B xA] `SignLogCapMomentSetup2752.dominates_7_8_3_5` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.9`** [xW  B  A] `SignLogCapMomentAverage2752.average_sign_to_adaptive_signPrice` (owner: `neon-1`)
      - [ ] **`CERT.3.2.ASM`** [xW  B  A] `SignLogCapMomentFlow2752.sign_price_le_2_16` (owner: `neon-1`)
    - [ ] **`CERT.3.ASM`** [xW  B xA] `SignAdaptiveMoment2752.images2752_compressionBudgets` (owner: `neon-3`)
  - [ ] **`CERT.4`** [xW  B  A] `VerifierLimits2752.limits_proved` (owner: `main`)
  - [ ] **`CERT.5`** [xW  B  A] `VerifierLimits2752.limits_proved` (owner: `main`)
  - [ ] **`CERT.6`** [xW  B  A] `VerifierLimits2752.limits_proved` (owner: `main`)
  - [ ] **`CERT.7`** *(group: Certificate.security (Uniform2752FinalAssembly2752: 22 inputs + size-chain) — 0/71 leaves)*
    - [ ] **`R`** *(group: ReaderInputs (14 inputs of FinalAssembly2752) — 0/37 leaves)*
      - [ ] **`R.1`** [xW  B  A] `SignLogInstalledGridScope2752.scope_log` (owner: `neon-2`)
      - [ ] **`R.2`** [xW  B xA] `ReaderPaidCylinder2752.reader_ft` (owner: `neon-2`)
      - [ ] **`R.3`** [xW  B xA] `ReaderPaidCylinder2752.reader_fs` (owner: `neon-2`)
      - [ ] **`R.4`** [xW  B xA] `ReaderPaidCylinder2752.reader_fb` (owner: `neon-2`)
      - [ ] **`R.5`** [xW  B xA] `ReaderPaidCylinder2752.reader_fo` (owner: `neon-2`)
      - [ ] **`R.6`** [xW  B  A] `Uniform2752ReaderInputs2752.reader_rows` (owner: `neon-2`)
      - [ ] **`R.7`** [xW  B xA] `Uniform2752ReaderLogRecord.reader_factors` (owner: `neon-1`)
      - [ ] **`R.8`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_T` (owner: `neon-2`)
      - [ ] **`R.9`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_rep` (owner: `neon-2`)
      - [ ] **`R.10`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_hu` (owner: `neon-2`)
      - [ ] **`R.11`** [xW  B  A] `ReaderForwardLeaves2752.tagInputs2752_full` (owner: `neon-2`)
      - [ ] **`R.12`** [ W  B  A] `Uniform2752ReaderInputs2752.TagLeafProjection.panels` (owner: *unowned*)
      - [ ] **`R.13`** *(group: ReaderInputs.bounds (boundsOpenOfInputs, census 1.1.1.13) — 0/22 leaves)*
        - [ ] **`R.13.1`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.count` (owner: `neon-2`)
        - [ ] **`R.13.2`** *(group: Concrete selector, posterior kernel, and rowCount (K0-K2) — 0/2 leaves)*
          - [ ] **`R.13.2.1`** [xW  B  A] `ReaderConcreteKernel2752.prodDraw_and_liftedPerm2752` (owner: *unowned*)
          - [ ] **`R.13.2.2`** [ W  B  A] `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` (owner: *unowned*)
        - [ ] **`R.13.3`** [xW  B  A] `ReaderInstalledSuffixBill2752.localPay_of_suffix_bill` (owner: `neon-3`)
        - [ ] **`R.13.4`** *(group: Step agreement & IssuedEvidence on S.back (census 4.5) — 0/3 leaves)*
          - [ ] **`R.13.4.1`** [xW  B  A] `Uniform2752ReaderAgreeStep2752.agreeStep_of_issued_bridge` (owner: `neon-2`)
          - [ ] **`R.13.4.2`** [xW  B  A] `ReaderMaskAccepted2752.paidSplit_maskExcludes_and_live` (owner: `neon-3`)
          - [ ] **`R.13.4.3`** [xW  B  A] `Uniform2752NonceProducedAgreement2752.produced_agreement_and_issued_evidence` (owner: `neon-3`)
        - [ ] **`R.13.5`** *(group: Concrete GD walk, gates, and live fees (census 4.4) — 0/2 leaves)*
          - [ ] **`R.13.5.1`** [xW  B xA] `ReaderInstalledWalkGates2752.concrete_gd_walk_and_gates` (owner: `neon-3`)
          - [ ] **`R.13.5.2`** [xW  B  A] `ReaderInstalledLiveFees2752.r6_classifier_and_fibre_hits` (owner: `neon-3`)
        - [ ] **`R.13.6`** *(group: Row charges, hit bounds, and pointwise budget (census 4.7) — 0/2 leaves)*
          - [ ] **`R.13.6.1`** [ W  B  A] `ReaderRowCharges2752.hit_dq_mid_up_j_bounds` (owner: `neon-1`)
          - [ ] **`R.13.6.2`** [ W  B  A] `ReaderRowCharges2752.mass_transfer_and_pointwise_budget` (owner: `neon-1`)
        - [ ] **`R.13.7`** [ W  B  A] `Uniform2752NonceInstalledPopulation2752.grid_population_residuals` (owner: `neon-2`)
        - [ ] **`R.13.8`** *(group: Bundle E (9.*) replay & cell-measure obligations feeding gridBounds_of_place_pop — 0/9 leaves)*
          - [ ] **`R.13.8.1`** [xW  B  A] `ReaderMeasureIntegration2752.measure_to_issued_roots` (owner: `opus-g1`)
          - [ ] **`R.13.8.2`** [xW  B  A] `ReaderReceiptOrders2752.receipt_at_orders` (owner: `opus-g1`)
          - [ ] **`R.13.8.4`** *(group: Bundle E (9.3) offerCarry, Offered -> EligiblePaid, and PaidInactiveSuccess — 0/4 leaves)*
            - [ ] **`R.9.3.A`** [xW  B xA] `Uniform2752NonceMemberCarry.paidCells_offer` (owner: `opus-g1`)
            - [ ] **`R.9.3.B`** [xW  B xA] `Uniform2752NonceMemberCarry.offered_to_eligiblePaid` (owner: `opus-g1`)
            - [ ] **`R.9.3.C`** [ W  B  A] `Uniform2752NonceMemberCarry.paidInactiveSuccess` (owner: *unowned*)
            - [ ] **`R.5.4.3.3.7`** [ W  B  A] `ReaderNormalizedStart2752.deterministic_normalized_observation` (owner: *unowned*)
          - [ ] **`R.13.8.5`** [xW  B  A] `ReaderResultAcross2752.resultAcross` (owner: `opus-g1`)
          - [ ] **`R.13.8.6`** [xW  B  A] `ReaderBuilderAcross2752.builderAcross_9_2_1` (owner: `opus-g1`)
          - [ ] **`R.13.8.7`** [xW  B  A] `ReaderRecordAtDeep2752.recordAt_eq_deep_record` (owner: `opus-g1`)
        - [ ] **`R.13.ASM`** [xW  B  A] `Uniform2752ReaderInputs2752.boundsOpenOfInputs` (owner: `neon-2`)
      - [ ] **`R.14`** *(group: ReaderInputs.transfer (ConcretePopulationSpec.transfer, census 1.1.1.14) — 0/3 leaves)*
        - [ ] **`R.14.1`** [ W  B  A] `ReaderMenuMaskStable2752.concrete_columnLaw` (owner: *unowned*)
        - [ ] **`R.14.2`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`)
        - [ ] **`R.14.ASM`** [xW  B  A] `ReaderConcretePopulation2752.ConcretePopulationSpec.transfer` (owner: `neon-2`)
    - [ ] **`L`** *(group: LowInputs (4 inputs of FinalAssembly2752) — 0/22 leaves)*
      - [ ] **`L.1`** *(group: LowInputs.rows (CommonPairRows via finalCertificate) — 0/5 leaves)*
        - [ ] **`L.1.1`** [xW  B xA] `SourceLowLoad06_2752.finalRow_loads_00_09` (owner: `neon-1`)
        - [ ] **`L.1.2`** [xW  B xA] `SourceLowLoad10_2752.finalRow_loads_10_19` (owner: `neon-1`)
        - [ ] **`L.1.3`** [xW  B xA] `SourceLowLoad20_2752.finalRow_loads_20_27` (owner: `neon-1`)
        - [ ] **`L.1.4`** [xW  B  A] `SourceLowBridge2752.finalCertificate_of_rows` (owner: `neon-2`)
        - [ ] **`L.1.ASM`** [xW  B  A] `SourceLowBridge2752.low_rows_of_final` (owner: `neon-2`)
      - [ ] **`L.2`** *(group: LowInputs.terminal (naturalDeck dutyPrice via finalCertificate) — 0/1 leaves)*
        - [ ] **`L.2.ASM`** [xW  B  A] `SourceLowBridge2752.low_terminal_of_final` (owner: `neon-2`)
      - [ ] **`L.3`** *(group: LowInputs.joint (Interior joint bound, census 6.2) — 0/9 leaves)*
        - [ ] **`L.3.1`** [xW  B  A] `Uniform2752InteriorQuotedAssembly.quoted_slices_75` (owner: `neon-2`)
        - [ ] **`L.3.2`** [ W  B  A] `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` (owner: `carbon-2`)
        - [ ] **`L.3.3`** *(group: Joint nontriple catalog & HRef levels (opus-b1-joint-staged bd3ad22891) — 0/4 leaves)*
          - [ ] **`L.3.3.1`** [xW  B  A] `Uniform2752InteriorJointConcreteLayout.firstRank_and_encoding` (owner: `opus-b1`)
          - [ ] **`L.3.3.2`** [xW  B  A] `Uniform2752InteriorJointHRefLevels.hrefPrices_bill_le` (owner: `opus-b1`)
          - [ ] **`L.3.3.3`** [xW  B  A] `Uniform2752InteriorBandGridBill.grid_bill` (owner: `opus-b1`)
          - [ ] **`L.3.3.4`** [xW  B  A] `Uniform2752InteriorJointNontripleCatalog.firstNontriple` (owner: `opus-b1`)
        - [ ] **`L.3.4`** *(group: Interior exact sum bound across 75 priced pairs (census 6.2.3) — 0/2 leaves)*
          - [ ] **`L.3.4.0`** [xW  B  A] `Uniform2752InteriorPairBridge2752.exactSum_le_of_pairBound` (owner: `neon-1`)
          - [ ] **`L.3.4.1`** [ W  B  A] `Uniform2752InteriorPairAll75.pairBound_all_75` (owner: *unowned*)
        - [ ] **`L.3.ASM`** [ W  B  A] `Uniform2752InteriorParamIntegrated.interior_joint_bound` (owner: `carbon-2`)
      - [ ] **`L.4`** *(group: LowInputs.late (lateSum2752 standalone, census 6.3) — 0/7 leaves)*
        - [ ] **`L.4.1`** [xW  B  A] `FastEndDP2752.fast_end_dp` (owner: `neon-3`)
        - [ ] **`L.4.2`** [xW  B  A] `Uniform2753Sides.Sides.cost_eq` (owner: `neon-2`)
        - [ ] **`L.4.3`** [xW  B  A] `Uniform2752LateDirectLow6.low_345_and_6_and_open_weighted` (owner: `neon-2`)
        - [ ] **`L.4.4`** [xW  B  A] `Uniform2752LateWeightedRankTables.late_exact_and_rank_tables` (owner: `neon-2`)
        - [ ] **`L.4.5`** [xW  B  A] `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` (owner: `neon-2`)
        - [ ] **`L.4.6`** [xW  B  A] `Uniform2752LateProductFastDPProof.late_product_fast_dp` (owner: `neon-2`)
        - [ ] **`L.4.ASM`** [xW  B  A] `Uniform2752LatePort.lateSum2752` (owner: `neon-2`)
    - [ ] **`H`** *(group: HeavyInputs (4 inputs of FinalAssembly2752) — 0/8 leaves)*
      - [ ] **`H.1`** *(group: HeavyInputs.sweepRetained (census 3.1) — 0/3 leaves)*
        - [ ] **`H.1.1`** [xW  B xA] `Uniform2752SweepDirected.sweep_of_directed_check` (owner: `neon-1`)
        - [ ] **`H.1.2`** [xW  B xA] `Uniform2752SweepTransferGraph.sweep_ready_and_transfer_graph` (owner: `neon-1`)
        - [ ] **`H.1.ASM`** [xW  B xA] `Uniform2752SweepBridge.heavy_sweepRetained` (owner: `neon-1`)
      - [ ] **`H.2`** *(group: HeavyInputs.firstRetained (census 3.2) — 0/2 leaves)*
        - [ ] **`H.2.1`** [xW  B xA] `Uniform2752S1bCheckLoadFast.tables_of_load` (owner: `neon-1`)
        - [ ] **`H.2.ASM`** [xW  B xA] `Uniform2752S1bAll.firstRetained_closed` (owner: `neon-1`)
      - [ ] **`H.3`** *(group: HeavyInputs.middleRetained (census 3.3) — 0/1 leaves)*
        - [ ] **`H.3.ASM`** [xW  B xA] `Uniform2752S1bAll.middleRetained_closed` (owner: `neon-1`)
      - [ ] **`H.4`** *(group: HeavyInputs.finalDate (census 3.4) — 0/2 leaves)*
        - [ ] **`H.4.1`** [xW  B xA] `HeavyFinalSlabs0.final_slabs_0_1_2` (owner: `neon-1`)
        - [ ] **`H.4.ASM`** [xW  B xA] `HeavyFinalDate2752.finalDate_closed` (owner: `neon-1`)
    - [ ] **`S`** *(group: int3 size-chain modules consumed by SecurityClose2752 — 0/3 leaves)*
      - [ ] **`S.1`** [xW  B  A] `Alias29CachedRows.cached_rows_and_integer_step` (owner: `neon-3`)
      - [ ] **`S.2`** [xW  B  A] `Uniform2754ReplayVerified15.load_15_to_21_split` (owner: `neon-3`)
      - [ ] **`S.3`** [xW  B  A] `ShrinkTrim2752.trim_block_tree_folded` (owner: `neon-3`)
    - [ ] **`CERT.7.ASM`** [xW  B  A] `Uniform2752FinalAssembly2752.images2752_security_of_inputs` (owner: `primary`)
  - [ ] **`CERT.8`** *(group: Certificate.termination (SignLogCapTotalTermination2752) — 0/16 leaves)*
    - [ ] **`CERT.8.1`** [xW  B  A] `SignLogCapSubmission2752.verify_terminates` (owner: `main`)
    - [ ] **`CERT.8.2`** *(group: Sign termination & owner walk (census 7.7) — 0/13 leaves)*
      - [ ] **`CERT.8.2.1`** [xW  B  A] `Top2752KeygenTieFull.keyEvidence` (owner: `main`)
      - [ ] **`CERT.8.2.2`** [xW  B xA] `SignLogCapWalkPhi2752.holds_spend_and_offer_budget` (owner: `opus-b1`)
      - [ ] **`CERT.8.2.3`** *(group: Owner walk Live invariant (4 Lean modules by opus-b1; carbon-3 paper) — 0/4 leaves)*
        - [ ] **`CERT.8.2.3.1`** [xW  B xA] `SignLogCapWalkAccount2752.owner_spine_and_point` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.3.2`** [xW  B xA] `SignLogCapWalkLive2752.state_inv_and_frame_transport` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.3.3`** [xW  B xA] `SignLogCapWalkRootSweep2752.root_sweep_preserves_state_inv` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.3.4`** [ W  B  A] `SignLogCapWalkInit2752.live_at_initial_and_budget_hook` (owner: `opus-b1`)
      - [ ] **`CERT.8.2.4`** *(group: Owner walk local edges by cut group (opus-b1) — 0/6 leaves)*
        - [ ] **`CERT.8.2.4.1`** [xW  B  A] `SignLogCapWalkEdgeSeekTip2752.edge_seek` (owner: `neon-3`)
        - [ ] **`CERT.8.2.4.2`** [xW  B xA] `SignLogCapWalkEdgeScan2752.edge_nonrootScan_and_down` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.4.3`** [xW  B  A] `SignLogCapWalkEdgePair2752.edge_pair_deep` (owner: `neon-3`)
        - [ ] **`CERT.8.2.4.4`** [xW  B  A] `SignLogCapWalkEdgePair2752.edge_pair_indexed` (owner: `neon-3`)
        - [ ] **`CERT.8.2.4.5`** [xW  B xA] `SignLogCapWalkEdgeRoot2752.edge_root_and_childBack` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.4.6`** [ W  B  A] `SignLogCapWalkEdgeOffer2752.edge_atOffer_paid_and_empty` (owner: `opus-b1`)
      - [ ] **`CERT.8.2.ASM`** [ W  B  A] `SignLogCapTotalTermination2752.walk_at_top_of_edges` (owner: `opus-b1`)
    - [ ] **`CERT.8.3`** [xW  B  A] `VerifierLimits2752.limits_proved` (owner: `main`)
    - [ ] **`CERT.8.ASM`** [xW  B  A] `SignLogCapTotalTermination2752.termination_of_walk` (owner: `opus-b1`)
  - [ ] **`CERT.ASM`** [ W  B  A] `Uniform2752Certificate2752.images2752_certificate` (owner: `primary`)

## Full Leaf Table

| Leaf ID | Boxes | Est (d) | Module.Theorem | Premise Leaves | Owner | SHA | Job | Auditor / Verdict | Statement |
| :--- | :---: | ---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `CERT.ASM` | `[ W  B  A]` | 0.25 | `Uniform2752Certificate2752.images2752_certificate` | `CERT.1`, `CERT.2.ASM`, `CERT.3.ASM`, `CERT.4`, `CERT.5`, `CERT.6`, `CERT.7.ASM`, `CERT.8.ASM` | `primary` | — | — | — | `CERT assembly: ∃ C, ShrincsGolf.Certificate Alias29.U2752.images2752 C` |
| `CERT.1` | `[xW  B xA]` | 0.25 | `Images2752.images2752_admission` | — | `main` | `392d492523` | — | astra-w19 (SOUND) | `Alias29.U2752.images2752.Admission` |
| `CERT.4` | `[xW  B  A]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.VerificationCycles 502029 (via VerifierLimits2752.limits_proved, unconditional for any kg sg)` |
| `CERT.5` | `[xW  B  A]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | — | `502029 <= Alias29.U2752.images2752.sizes.signature * ShrincsGolf.VERIFICATION_CYCLES_PER_BYTE (via VerifierLimits2752.limits_proved)` |
| `CERT.6` | `[xW  B  A]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | — | `Alias29.U2752.images2752.VerificationCompressionLimit (via VerifierLimits2752.limits_proved)` |
| `CERT.2.1` | `[ W  B  A]` | 1.00 | `Top2752KeygenTie.keygen_tie_and_budget` | — | — | — | — | — | `∃ b, b.bound < CYCLE_LIMIT ∧ (∀ sk, ∃ T : KeygenTie.Tie sk, KeygenTie.budgetOf T = b ∧ T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK))` |
| `CERT.2.2` | `[ W  B  A]` | 1.00 | `Uniform2752KeyFailure.keygen_empty_root_witness` | `CERT.2.1` | — | — | — | — | `∀ sk, ∃ (D : Finset Query) (x : ∀ j : Site, Draw (D → BitVec 256) j), footprint (liftM (KeygenTie.plan.lost sk)) ⊆ D ∧ (∀ g, evalWithAnswerFn (extend D ∅ g) (KeygenTie.plan.tree sk) = none → EmptyRoot x g)` |
| `CERT.2.3.1` | `[ W  B  A]` | 0.50 | `SignLogComplete2752.issued_wire_and_accepts` | — | — | — | — | — | `Concrete Issued.Wire images2752.sizes.signature Salt Body, query : Message → Salt → Query, and accepts predicate` |
| `CERT.2.3.2` | `[ W  B  A]` | 1.00 | `SignLogComplete2752.issued_signing_sound` | `CERT.2.3.1` | — | — | — | — | `∀ h sk m pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk → Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) fuel slots` |
| `CERT.2.3.3` | `[ W  B  A]` | 1.00 | `SignLogComplete2752.issued_verify_sound` | `CERT.2.3.1` | — | — | — | — | `∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk)` |
| `CERT.2.4` | `[ W  B  A]` | 1.00 | `SignLogMarkTail2752.target_stages_has_rows` | — | — | — | — | — | `∀ sk m μ, SignerLog.Scan.TargetStages.HasRows sk m μ` |
| `CERT.2.5` | `[ W  B  A]` | 1.00 | `SignLogMarkTail2752.target_stages_actual_cover` | — | — | — | — | — | `∀ sk m, SignerLog.Scan.TargetStages.ActualCover sk m` |
| `CERT.2.ASM` | `[ W  B  A]` | 0.50 | `SignLogCompleteRows2752.images2752_complete_rows` | `CERT.2.1`, `CERT.2.2`, `CERT.2.3.2`, `CERT.2.3.3`, `CERT.2.4`, `CERT.2.5` | — | — | — | — | `CERT.2 assembly: Alias29.U2752.images2752.Completeness via images2752_complete_rows` |
| `CERT.3.1.1` | `[xW  B  A]` | 0.50 | `Top2752KeygenTieFull.tie` | — | `main` | `2a821cebe9` | — | — | `KeygenTie.tie, tie_hm, and tie_fits unconditionally on main (Top2752KeygenTieFull:86-116)` |
| `CERT.3.1.2` | `[xW  B  A]` | 0.50 | `Top2752KeygenTieFull.moment_2752` | `CERT.3.1.1` | `main` | `2a821cebe9` | — | — | `∀ sk : SecretKey, images2752.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER (Top2752KeygenTieFull:119; equiv Adaptive.price ≤ 2^16 via SignAdaptiveMoment:77)` |
| `CERT.3.2.1` | `[xW  B xA]` | 0.50 | `SignLogCapMoment2752.continuation_room_and_rate` | — | `neon-1` | `1069169216` | — | neon-3 (SOUND) | `(20324 : ℝ) ≤ value2752 ∧ lower_rate ∧ tree_rate (census 7.8.1-7.8.2)` |
| `CERT.3.2.2` | `[xW  B xA]` | 1.00 | `SignLogCapMomentSetup2752.setup_of_builder_scan` | `CERT.3.2.1`, `CERT.3.2.8`, `CERT.3.2.R` | `neon-1` | `1069169216` | — | neon-3 (SOUND) | `Signing trace block count setup: compBlocks_eq_listBlocks, setup_of_builder_scan, terminal_of_guard, frozen_of_segments (census 7.8.3, C1 fixed)` |
| `CERT.3.2.3` | `[xW  B xA]` | 1.00 | `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` | `CERT.3.2.2`, `CERT.3.2.6.0`, `CERT.3.2.R` | `neon-1` | `2b597bf710` | — | opus-e1 (SOUND) | `Stage recurrence fiber law, width_affine_cap, ownerCost/ht0/ht1_sheetInner, skip_of_unread (census 7.8.5 / 7.8.5.5; M-1 lift SignLogCapMomentLift2752 SOUND by opus-e1 @ 2b597bf710, consumes hfresh_w)` |
| `CERT.3.2.4` | `[xW  B xA]` | 1.00 | `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` | `CERT.3.2.2` | `neon-1` | `1069169216` | — | neon-3 (SOUND) | `Transcript conditioning: scan_not_mem_before, expect_fiber_unread, fiber_skip_le, fiber_fresh_le (census 7.8.5.6*)` |
| `CERT.3.2.5` | `[xW  B xA]` | 1.00 | `SignLogCapMomentReplay2752.shared_of_unread` | `CERT.3.2.3`, `CERT.3.2.4`, `CERT.3.2.7` | `neon-1` | `2b597bf710` | — | opus-e1 (SOUND) | `Replay stratum witness and shared_of_unread moment transfer (census 7.8.6; M-1 lift SignLogCapMomentLift2752 SOUND by opus-e1 @ 2b597bf710, consumes hshared_s)` |
| `CERT.3.2.6.0` | `[xW  B  A]` | 0.75 | `SignLogCapMomentFresh2752.hfresh_w_concrete` | `CERT.3.2.1`, `CERT.3.2.K`, `CERT.3.2.CH`, `CERT.3.2.6.1`, `CERT.3.2.6.2`, `CERT.3.2.6.3`, `CERT.3.2.6.4` | `neon-1` | `6f82967f2b` | — | — | `sheet15Flow bridge, hfresh_w_concrete (neon-1 @ 6f82967f2b / 4c3706104e; neon-3 audit found blocking M1-1: hclass assumes mark constancy on sign-only transcript c; HTPrice @ 4ef7cfb19e PASSED)` |
| `CERT.3.2.6.1` | `[xW  B  A]` | 1.00 | `SignLogCapMomentFresh2752.hstage0` | `CERT.3.2.1`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | — | `Stage 0 search-array coupling reduction (_of_coupling @ neon-1 4c3706104e; census 7.8.5.5.1)` |
| `CERT.3.2.6.2` | `[xW  B  A]` | 1.00 | `SignLogCapMomentFresh2752.hstage1` | `CERT.3.2.1`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | — | `Stage 1 search-array coupling reduction (_of_coupling @ neon-1 4c3706104e; census 7.8.5.5.2)` |
| `CERT.3.2.6.3` | `[xW  B  A]` | 1.00 | `SignLogCapMomentFresh2752.hstage2` | `CERT.3.2.1`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | — | `Stage 2 search-array coupling reduction (_of_coupling @ neon-1 4c3706104e; census 7.8.5.5.3)` |
| `CERT.3.2.6.4` | `[xW  B  A]` | 1.00 | `SignLogCapMomentFresh2752.hstage3` | `CERT.3.2.1`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | — | `Stage 3 search-array coupling reduction (_of_coupling @ neon-1 4c3706104e; census 7.8.5.5.4 + 7.8.7)` |
| `CERT.3.2.6.H` | `[xW  B xA]` | 1.00 | `SignLogCapMomentCoupling2752.hhard_4stages` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hhard (4 stages) feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.B` | `[xW  B xA]` | 0.75 | `SignLogCapMomentCoupling2752.hbad` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hbad feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.F` | `[xW  B xA]` | 0.75 | `SignLogCapMomentCoupling2752.hfail` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hfail feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.S` | `[xW  B xA]` | 0.75 | `SignLogCapMomentCoupling2752.hstop` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hstop feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.C` | `[ W  B  A]` | 1.00 | `SignLogCapMomentCoupling2752.hcouple_4stages` | — | `neon-1` | — | — | — | `hcouple (4 stages; math carbon-3 Stage 2 + falsifier @ 55e8226a09, Lean with neon-1 afterwards)` |
| `CERT.3.2.K` | `[xW  B xA]` | 0.75 | `SignLogCapMomentPrefix2752.keyed_trace_wiring` | `CERT.3.2.K2` | `opus-d1` | `1e4f735758` | — | neon-3 (SOUND) | `Keyed instantiation wiring under keygen (tree0, mark0) conditioning resolving M1-1 (opus-d1 @ 1e4f735758)` |
| `CERT.3.2.K2` | `[ W  B  A]` | 1.00 | `SignLogCapMomentWitness2752.witness_at_tree0_mark0` | — | — | — | — | — | `Witness holds at (tree0 sk m kv, mark0 sk kv) across each keyView class (math: carbon-3-cert-k2 Stage 1 @ 85822eb857, 75-120 LoC est; Lean unowned)` |
| `CERT.3.2.CH` | `[xW  B xA]` | 1.00 | `SignLogCapMomentChain2752.stage_chain_fiber` | `CERT.3.2.1` | `opus-d1` | `2cb5cf89f8` | — | neon-3 (SOUND) | `Generic stage_chain_fiber plus concrete stage-end times and keyRead wiring (opus-d1 @ 2cb5cf89f8, Mathlib only, one-file rc 0)` |
| `CERT.3.2.R` | `[xW  B xA]` | 1.00 | `SignLogCapMomentReach2752.fixedSegment_reach` | — | `opus-d1` | `2b454046cc` | — | neon-3 (SOUND) | `FixedSegment.reach run-transfer lemma feeding 3.2.2, 3.2.3, and 3.2.7 (opus-d1 @ 2b454046cc, no premises, one-file rc 0)` |
| `CERT.3.2.7` | `[ W  B  A]` | 1.00 | `SignLogCapMomentShared2752.hshared_s_prefix_price` | `CERT.3.2.1`, `CERT.3.2.R`, `CERT.3.2.CH` | `opus-d1` | — | — | — | `hshared_s prefix price (hshared_kind written at opus-d1 1e4f735758; pinned prefCost/tailCost + htail_fiber open; NOTE: hdom holds with equality by construction on c5f84a91a4, so 3.2.2-3.2.7 must bound closing transition on THIS trace)` |
| `CERT.3.2.T` | `[xW  B xA]` | 1.00 | `SignLogCapMomentTrace2752.concrete_signing_trace_partition` | — | `opus-d1` | `400e72a1e8` | — | opus-e1 (SOUND) | `Concrete signing trace partition lemma feeding hdom (census 7.8.3.5; opus-d1-moment-tail @ 400e72a1e8, trace data de2d11ae25, no premises)` |
| `CERT.3.2.8` | `[xW  B xA]` | 1.00 | `SignLogCapMomentSetup2752.dominates_7_8_3_5` | — | `opus-d1` | `400e72a1e8` | — | opus-e1 (SOUND) | `7.8.3.5 dominates (hdom): holds with equality by construction on opus-d1-moment-tail @ 400e72a1e8 (no premises; closing transition price moves to 3.2.2-3.2.7)` |
| `CERT.3.2.9` | `[xW  B  A]` | 1.00 | `SignLogCapMomentAverage2752.average_sign_to_adaptive_signPrice` | `CERT.3.2.1` | `neon-1` | `2b597bf710` | — | — | `AverageSign to adaptive signPrice bridge via traceOfMsg + SignAverageMoment/SignAdaptiveMoment (M-2 fixed at 2b597bf710)` |
| `CERT.3.2.ASM` | `[xW  B  A]` | 0.75 | `SignLogCapMomentFlow2752.sign_price_le_2_16` | `CERT.3.2.1`, `CERT.3.2.2`, `CERT.3.2.3`, `CERT.3.2.4`, `CERT.3.2.5`, `CERT.3.2.6.0`, `CERT.3.2.7`, `CERT.3.2.T`, `CERT.3.2.8`, `CERT.3.2.9` | `neon-1` | `2b597bf710` | — | — | `moment assembly: StageLaws/Replay/SetupTrace + AverageSign bridge -> ∀ sk, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16 (M-1/M-2 at 2b597bf710)` |
| `CERT.3.ASM` | `[xW  B xA]` | 0.25 | `SignAdaptiveMoment2752.images2752_compressionBudgets` | `CERT.3.2.ASM` | `neon-3` | `a9dfa5ee12` | — | opus-e1 (SOUND) | `CERT.3 assembly: Alias29.U2752.images2752.CompressionBudgets via images2752_compressionBudgets_iff (sole premise CERT.3.2.ASM; pending VM P-...23 cert3asm)` |
| `CERT.7.ASM` | `[xW  B  A]` | 0.50 | `Uniform2752FinalAssembly2752.images2752_security_of_inputs` | `R.1`, `R.2`, `R.3`, `R.4`, `R.5`, `R.6`, `R.7`, `R.8`, `R.9`, `R.10`, `R.11`, `R.12`, `R.13.ASM`, `R.14.ASM`, `L.1.ASM`, `L.2.ASM`, `L.3.ASM`, `L.4.ASM`, `H.1.ASM`, `H.2.ASM`, `H.3.ASM`, `H.4.ASM`, `S.1`, `S.2`, `S.3` | `primary` | `8b0dacbaa7` | — | — | `CERT.7 assembly: Alias29.U2752.images2752.Security from 22 inputs + int3 size-chain (R.7 caveat: preparedReader and physicalReader must be instantiated at constant rows Ut₀ hb C)` |
| `S.1` | `[xW  B  A]` | 0.50 | `Alias29CachedRows.cached_rows_and_integer_step` | — | `neon-3` | `8b0dacbaa7` | — | — | `Alias29CachedRows / Alias29Eval* / Alias29IntegerBase feeding Alias29IntegerStep in SecurityClose2752` |
| `S.2` | `[xW  B  A]` | 0.50 | `Uniform2754ReplayVerified15.load_15_to_21_split` | — | `neon-3` | `8b0dacbaa7` | — | — | `Split Uniform2754Load15..21{Defs,Sizes,Join,Stage1..10} feeding Uniform2754ReplayVerified15..21` |
| `S.3` | `[xW  B  A]` | 0.50 | `ShrinkTrim2752.trim_block_tree_folded` | — | `neon-3` | `78f735ed25` | — | — | `TrimBlockTree: 525 wrapper modules folded into 15 passZip/answerZip modules (-1.38 MB raw, -510 mods; trim-main @ 78f735ed25)` |
| `CERT.8.1` | `[xW  B  A]` | 0.25 | `SignLogCapSubmission2752.verify_terminates` | — | `main` | `392d492523` | — | — | `∀ h sk, (evalWithAnswerFn h (images2752.run .keygen sk)).cycles < CYCLE_LIMIT (SignLogCapSubmission2752.verify_terminates)` |
| `CERT.8.2.1` | `[xW  B  A]` | 0.25 | `Top2752KeygenTieFull.keyEvidence` | — | `main` | `2a821cebe9` | — | — | `KeyEvidence images2752 Keygen.RootPackets.Pair unconditionally on main (Top2752KeygenTieFull:131; census 7.7.1)` |
| `CERT.8.2.2` | `[xW  B xA]` | 1.00 | `SignLogCapWalkPhi2752.holds_spend_and_offer_budget` | — | `opus-b1` | `61ac1c934d` | — | neon-3 (SOUND) | `Owner walk potential (SignLogCapWalkPhi2752 + SignLogCapWalkOfferLeft2752): Holds H (left H x) x, holds_initial, holds_spend, and callback budget premises of paid_edge (census 7.7.3.3.2.1, opus-b1-term77 @ 61ac1c934d, local rc 0)` |
| `CERT.8.2.3.1` | `[xW  B xA]` | 0.75 | `SignLogCapWalkAccount2752.owner_spine_and_point` | — | `opus-b1` | `61ac1c934d` | — | neon-3 (SOUND) | `OwnerAccount, OwnerControl, OwnerLengths, OwnerIdle, OwnerScanning, OwnerRest, OwnerStack, OwnerPoint + Usage sums (census 7.7.3.3.2.2; revised At takes ownerTop p at 61ac1c934d, pending VM term77)` |
| `CERT.8.2.3.2` | `[xW  B xA]` | 1.00 | `SignLogCapWalkLive2752.state_inv_and_frame_transport` | `CERT.8.2.3.1` | `opus-b1` | `3aaacffcc0` | — | neon-3 (SOUND) | `SignLogCapWalkUsage2752 + SignLogCapWalkLive2752: WalkCtx, TreeRegs, OfferRegs (W-1/W-2 fixed), RetainedState, PhysicalState, StateInv, usage sums (opus-b1 @ 3aaacffcc0; entry-fix e u for 0x18f8 in walk-main rebase)` |
| `CERT.8.2.3.3` | `[xW  B xA]` | 1.00 | `SignLogCapWalkRootSweep2752.root_sweep_preserves_state_inv` | `CERT.8.2.3.2` | `opus-b1` | `65082e51bb` | — | neon-3 (SOUND) | `Owner root 0x101040 instantiation of root_fresh_descend, child_return_fresh_scan, reload_resumed_with_step, pop/drained, orient, advance_half_step (opus-b1 @ 65082e51bb, built locally)` |
| `CERT.8.2.3.4` | `[ W  B  A]` | 0.75 | `SignLogCapWalkInit2752.live_at_initial_and_budget_hook` | `CERT.8.2.2`, `CERT.8.2.3.2` | `opus-b1` | — | — | — | `Initiality Source + Start -> LiveAt ctx (budget H) t0 and BudgetOK accounting hook (census 7.7.3.3.2.2; carbon-3 paper)` |
| `CERT.8.2.4.1` | `[xW  B  A]` | 1.00 | `SignLogCapWalkEdgeSeekTip2752.edge_seek` | `CERT.8.2.2`, `CERT.8.2.3.2` | `neon-3` | `eb34ed57d7` | — | — | `edge_seek & edge_tip: Cut 1 (nonrootSeek full exit + nonfull dispatch) and Cut 2 (tipAt Store.leaf) local Edge lemmas (census 7.7.3.3.2.3; neon-3-walk-edges @ eb34ed57d7)` |
| `CERT.8.2.4.2` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgeScan2752.edge_nonrootScan_and_down` | `CERT.8.2.2`, `CERT.8.2.3.2` | `opus-b1` | `61ac1c934d` | — | neon-3 (SOUND) | `Cuts 3 & 4 (nonrootScan partner hit & exhaustion + nonrootDown) local Edge lemmas (census 7.7.3.3.2.3; opus-b1 @ 61ac1c934d, local rc 0, 6.8 GB peak)` |
| `CERT.8.2.4.3` | `[xW  B  A]` | 1.00 | `SignLogCapWalkEdgePair2752.edge_pair_deep` | `CERT.8.2.2`, `CERT.8.2.3.2` | `neon-3` | `eb34ed57d7` | — | — | `Cut 5 (nonrootMatch deep save 4 <= r < d.count) local Edge lemma (census 7.7.3.3.2.3; neon-3-walk-edges @ eb34ed57d7)` |
| `CERT.8.2.4.4` | `[xW  B  A]` | 1.00 | `SignLogCapWalkEdgePair2752.edge_pair_indexed` | `CERT.8.2.2`, `CERT.8.2.3.2` | `neon-3` | `eb34ed57d7` | — | — | `Cuts 6a & 6b (nonrootMatch indexed r in {2,3}, Accept and reject) local Edge lemmas (census 7.7.3.3.2.3; neon-3-walk-edges @ eb34ed57d7)` |
| `CERT.8.2.4.5` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgeRoot2752.edge_root_and_childBack` | `CERT.8.2.2`, `CERT.8.2.3.3` | `opus-b1` | `65082e51bb` | — | neon-3 (SOUND) | `Cuts 7a-7d (rootFresh, childBack root & deep, rootPending) local Edge lemmas (opus-b1 @ 65082e51bb, built locally)` |
| `CERT.8.2.4.6` | `[ W  B  A]` | 1.00 | `SignLogCapWalkEdgeOffer2752.edge_atOffer_paid_and_empty` | `CERT.8.2.2`, `CERT.8.2.3.3` | `opus-b1` | — | — | — | `Cuts 8a-8d & Cut 9 (atOffer paid_edge all 4 judge outcomes & empty_edge miss; includes Bundle H capwalk 8.1.2.1.1.8) (census 7.7.3.3.2.3)` |
| `CERT.8.2.ASM` | `[ W  B  A]` | 0.50 | `SignLogCapTotalTermination2752.walk_at_top_of_edges` | `CERT.8.2.1`, `CERT.8.2.3.4`, `CERT.8.2.4.1`, `CERT.8.2.4.2`, `CERT.8.2.4.3`, `CERT.8.2.4.4`, `CERT.8.2.4.5`, `CERT.8.2.4.6` | `opus-b1` | — | — | — | `CERT.8.2 assembly: ∀ h x, WalkAtTop h x via OwnerWalk.walk_of_edges (census 7.7.3.3.2)` |
| `CERT.8.3` | `[xW  B  A]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | — | `∀ h x, (evalWithAnswerFn h (images2752.run .verify x)).cycles < CYCLE_LIMIT (via VerifierLimits2752.limits_proved)` |
| `CERT.8.ASM` | `[xW  B  A]` | 0.25 | `SignLogCapTotalTermination2752.termination_of_walk` | `CERT.8.1`, `CERT.8.2.1`, `CERT.8.2.ASM`, `CERT.8.3` | `opus-b1` | `49d6ba9366` | — | — | `CERT.8 assembly: Alias29.U2752.images2752.Termination via termination_of_walk (conditional assembler)` |
| `R.1` | `[xW  B  A]` | 0.50 | `SignLogInstalledGridScope2752.scope_log` | — | `neon-2` | `6d3d379e0c` | — | — | `logDomain a ⊆ PopulationScope.domain a Q (census 1.1.1.3)` |
| `R.2` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_ft` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk t x, UpperFacts (Ut₀ (paidFocusedCalls hb) ρ sk) t x 3 (census 1.1.1.5)` |
| `R.3` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_fs` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk s x, UpperFacts (Us₀ (paidFocusedCalls hb) ρ sk) s x 2 (census 1.1.1.6)` |
| `R.4` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_fb` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk b x, UpperFacts (Ub₀ (paidFocusedCalls hb) ρ sk) b x 1 (census 1.1.1.7)` |
| `R.5` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_fo` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk p x, OwnerFacts (Uo₀ (paidFocusedCalls hb) ρ sk) p x (census 1.1.1.8)` |
| `R.6` | `[xW  B  A]` | 0.50 | `Uniform2752ReaderInputs2752.reader_rows` | — | `neon-2` | `6d3d379e0c` | — | — | `RowsPremise D (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.9)` |
| `R.7` | `[xW  B xA]` | 1.00 | `Uniform2752ReaderLogRecord.reader_factors` | — | `neon-1` | `d762d933c8` | — | opus-e1 (SOUND) | `RowFactors (D := D) κ (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.10; pending VM P-...23-primary-r7)` |
| `R.8` | `[xW  B  A]` | 0.50 | `ReaderForwardLeaves2752.tagInputs2752_T` | `R.13.2.2` | `neon-2` | `6d3d379e0c` | — | — | `Tags (RawTable × Experiment.Seed D) Z for concrete selector sel (census 1.1.1.11a)` |
| `R.9` | `[xW  B  A]` | 0.50 | `ReaderForwardLeaves2752.tagInputs2752_rep` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `T.Represents (avgKeys nu (Experiment.original D)) (census 1.1.1.11b)` |
| `R.10` | `[xW  B  A]` | 0.50 | `ReaderForwardLeaves2752.tagInputs2752_hu` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) (census 1.1.1.11c)` |
| `R.11` | `[xW  B  A]` | 0.50 | `ReaderForwardLeaves2752.tagInputs2752_full` | `R.8` | `neon-2` | `6d3d379e0c` | — | — | `∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → 0 < T.mass k → T.live k (census 1.1.1.11d)` |
| `R.12` | `[ W  B  A]` | 1.00 | `Uniform2752ReaderInputs2752.TagLeafProjection.panels` | `R.8`, `R.13.2.2` | — | — | — | — | `Concrete TagLeafProjection (carry, coins, pk, desk) producing panels : T.B → PhysicalTag SignerLog.sub.sizes Empty (census 1.1.1.12; Lean unowned)` |
| `R.13.1` | `[xW  B  A]` | 0.50 | `ReaderConcretePopulation2752.ConcretePopulationSpec.count` | `R.9`, `R.13.2.2` | `neon-2` | `6d3d379e0c` | — | — | `(Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) = lostMass F T * Fintype.card (S.P.space (Q - 6)) (census 1.1.1.13.1)` |
| `R.13.2.1` | `[xW  B  A]` | 0.75 | `ReaderConcreteKernel2752.prodDraw_and_liftedPerm2752` | — | — | `6d3d379e0c` | — | — | `Concrete selector prodDraw, liftedPerm2752, idle_of_perm, rowCount_card_of_perm, and DecodedKernel.fiberEquiv (K0-K2; Lean written at 6d3d379e0c)` |
| `R.13.2.2` | `[ W  B  A]` | 1.00 | `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` | `R.13.2.1` | — | — | — | — | `Concrete posterior kernel K, Φ_S same' / per-base count equality same (Eqs. 1-2, also feeding transportedTuple_eq), tagRow_fresh, and obsHead_fresh instantiating ConcretePopulationSpec (Lean unowned)` |
| `R.13.3` | `[xW  B  A]` | 1.00 | `ReaderInstalledSuffixBill2752.localPay_of_suffix_bill` | `R.12`, `R.13.2.2`, `R.13.5.1` | `neon-3` | `0f43ad445d` | — | — | `Couple erun suffix steps (joinTape_tail + r.accepted DigTab) to S.B.layer (idle, hfee, hη) discharging BoundsOpenHypotheses.localPay (carbon-2 paper §3 mod 5, 4.4.7; 0f43ad445d fixes D2/D5/D6/D7/D10; D1/D3/D4/D8 open)` |
| `R.13.4.1` | `[xW  B  A]` | 0.50 | `Uniform2752ReaderAgreeStep2752.agreeStep_of_issued_bridge` | `R.13.2.2`, `R.14.2` | `neon-2` | `6d3d379e0c` | — | — | `Exact BoundsOpenHypotheses.agreeStep from IssuedEvidence via SignedRow.grid, scopeWalk, and Match.issue_advance (D1/D3/D4)` |
| `R.13.4.2` | `[xW  B  A]` | 0.75 | `ReaderMaskAccepted2752.paidSplit_maskExcludes_and_live` | `R.13.2.2`, `R.14.2` | `neon-3` | `0f43ad445d` | — | — | `Catch C1 Signing.digest -> held r.accepted; paidSplit stage-f failure -> MaskExcludes (hexcl), hplace, and hlive (carbon-2 paper §3 mod 1, 4.5.7; 0f43ad445d fixes D2/D5/D6/D7/D10; D1/D3/D4/D8 open)` |
| `R.13.4.3` | `[xW  B  A]` | 1.00 | `Uniform2752NonceProducedAgreement2752.produced_agreement_and_issued_evidence` | `R.13.4.2` | `neon-3` | `0f43ad445d` | — | — | `ProducedAgreement (hprod) on Receipt.Traced discharging IssuedEvidence on (S.rows, S.back) (carbon-2 paper §3 mod 2, 4.5.4, 5.7.2-4; 0f43ad445d fixes D2/D5/D6/D7/D10; D1/D3/D4/D8 open)` |
| `R.13.5.1` | `[xW  B xA]` | 1.00 | `ReaderInstalledWalkGates2752.concrete_gd_walk_and_gates` | `R.13.4.1`, `R.13.4.3`, `R.14.2` | `neon-3` | `11a7f3a761` | — | opus-g1 (SOUND) | `Construct concrete GD : GridData, Tf, hΔ, hgate; lift Trial.{x1, hX, fits, hIL} and release_pair (so, signal) across OnDraw + scopeWalk (carbon-2 paper §3 mod 3, 4.5.6; ReaderInstalledWalkGates2752 & named lemmas SOUND)` |
| `R.13.5.2` | `[xW  B  A]` | 1.00 | `ReaderInstalledLiveFees2752.r6_classifier_and_fibre_hits` | `R.13.5.1` | `neon-3` | `0f43ad445d` | — | — | `Concrete 8-kind R6 classifier (D0..Jx, hD0..j0, budget_of_kinds) and fibre_hits/union_hits bounds (eD, eM, eA) on S.B (carbon-2 paper §3 mod 4, 4.4.1-6; 0f43ad445d fixes D2/D5/D6/D7/D10; D1/D3/D4/D8 open)` |
| `R.13.6.1` | `[ W  B  A]` | 1.00 | `ReaderRowCharges2752.hit_dq_mid_up_j_bounds` | `R.13.5.2`, `R.14.2` | `neon-1` | — | — | — | `HitDQ, HitMid, HitUp, and J bounds (hD0, hM, hA, hJ) on concrete GD (census 4.7)` |
| `R.13.6.2` | `[ W  B  A]` | 1.00 | `ReaderRowCharges2752.mass_transfer_and_pointwise_budget` | `R.13.6.1` | `neon-1` | — | — | — | `Mass transfer (eD, eM, eA, 9.5) and pointwise row budget <= fee (census 1.1.1.13.7; includes Bundle H reader rows)` |
| `R.13.7` | `[ W  B  A]` | 0.75 | `Uniform2752NonceInstalledPopulation2752.grid_population_residuals` | `R.13.1`, `R.13.4.3`, `R.13.6.2`, `R.14.2` | `neon-2` | — | — | — | `Population bounds hI_pop, per-ω hKb (drawCharge_at), and hL_pop (hL_pop_of_preExchange) on shared S.back and S.readout (census 1.1.1.13.5, 5.1)` |
| `R.13.8.1` | `[xW  B  A]` | 1.00 | `ReaderMeasureIntegration2752.measure_to_issued_roots` | — | `opus-g1` | `e6291aba1d` | — | — | `Bundle E (a): integrate astra-w21-measure into astra-w23-issued-roots feeding ReaderPopulation2752.gridBounds_of_place_pop (opus-g1-replay9 @ e6291aba1d; 118 conflicted files on main, closure check first then port/merge)` |
| `R.13.8.2` | `[xW  B  A]` | 1.00 | `ReaderReceiptOrders2752.receipt_at_orders` | `R.13.8.1` | `opus-g1` | `e6291aba1d` | — | — | `Bundle E (b): Receipt.At.orders (census 9.3.2; opus-g1-replay9 @ e6291aba1d)` |
| `R.9.3.A` | `[xW  B xA]` | 0.50 | `Uniform2752NonceMemberCarry.paidCells_offer` | `R.13.8.1` | `opus-g1` | `151bd55282` | — | opus-e1 (SOUND) | `Bundle E (9.3): offerCarry core (paidCells_offer, menu-independent and satisfiable; opus-g1 replay9 @ 151bd55282, needs VM build)` |
| `R.9.3.B` | `[xW  B xA]` | 0.50 | `Uniform2752NonceMemberCarry.offered_to_eligiblePaid` | `R.9.3.A` | `opus-g1` | `151bd55282` | — | opus-e1 (SOUND) | `Bundle E (9.3): Offered -> EligiblePaid (Theorem 8.4, menu-independent and satisfiable; opus-g1 replay9 @ 151bd55282, needs VM build)` |
| `R.9.3.C` | `[ W  B  A]` | 0.75 | `Uniform2752NonceMemberCarry.paidInactiveSuccess` | `R.9.3.A`, `R.5.4.3.3.7` | — | — | — | — | `Bundle E (9.3): PaidInactiveSuccess for offerCarry start (consumes census 5.4.3.3.7)` |
| `R.5.4.3.3.7` | `[ W  B  A]` | 1.00 | `ReaderNormalizedStart2752.deterministic_normalized_observation` | `R.13.8.1` | — | — | — | — | `Build the deterministic normalized observation before installation (census 5.4.3.3.7; ReaderNormalizedStart2752 / NonceIsolated2752; unowned)` |
| `R.13.8.5` | `[xW  B  A]` | 0.75 | `ReaderResultAcross2752.resultAcross` | `R.13.8.1` | `opus-g1` | `8090c78102` | — | — | `Bundle E (9.4.2): one-hit off-tag-3 resultAcross + selectedReplay (opus-g1 selreplay @ 8090c78102 on integration-0101, not yet compiled, for next bundle)` |
| `R.13.8.6` | `[xW  B  A]` | 1.00 | `ReaderBuilderAcross2752.builderAcross_9_2_1` | `R.13.8.1` | `opus-g1` | `e6291aba1d` | — | — | `Bundle E (f): 9.2.1 builderAcross (already Lean at opus-g1-replay9 @ e6291aba1d)` |
| `R.13.8.7` | `[xW  B  A]` | 1.00 | `ReaderRecordAtDeep2752.recordAt_eq_deep_record` | `R.13.8.1` | `opus-g1` | `e6291aba1d` | — | — | `Bundle E (g): 9.1.3 RowGate/cell_layer and recordAt = Deep record (already Lean at opus-g1-replay9 @ e6291aba1d)` |
| `R.13.ASM` | `[xW  B  A]` | 0.50 | `Uniform2752ReaderInputs2752.boundsOpenOfInputs` | `R.13.1`, `R.13.2.2`, `R.13.3`, `R.13.4.1`, `R.13.4.3`, `R.13.5.1`, `R.13.5.2`, `R.13.6.2`, `R.13.7`, `R.13.8.2`, `R.9.3.B`, `R.9.3.C`, `R.13.8.5`, `R.13.8.6`, `R.13.8.7` | `neon-2` | `6d3d379e0c` | — | — | `R.13 assembly: ∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q panels b₀) hu Usable X fee η (via ReaderPopulation2752.gridBounds_of_place_pop)` |
| `R.14.1` | `[ W  B  A]` | 1.00 | `ReaderMenuMaskStable2752.concrete_columnLaw` | `R.13.2.2` | — | — | — | — | `7-layer liveCount stability on DirectData/directRows feeding columnLaw_of_fiber_shift (K3; Lean unowned)` |
| `R.14.2` | `[xW  B  A]` | 0.50 | `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` | `R.9`, `R.13.2.2`, `R.14.1` | `neon-2` | `6d3d379e0c` | — | — | `SignedRow.Room via liftedRoom_of_columnLaw and unified S.back giving BOTH Physical and PoolReadout (K3-K4, D5)` |
| `R.14.ASM` | `[xW  B  A]` | 0.50 | `ReaderConcretePopulation2752.ConcretePopulationSpec.transfer` | `R.1`, `R.9`, `R.14.1`, `R.14.2`, `CERT.2.ASM` | `neon-2` | `6d3d379e0c` | — | — | `R.14 assembly: logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q))` |
| `L.1.1` | `[xW  B xA]` | 1.00 | `SourceLowLoad06_2752.finalRow_loads_00_09` | — | `neon-1` | `e731462158` | — | opus-e1 (SOUND) | `∀ t : Fin 28, t.val < 10 → finalRow t = true (per-load SourceLowLoad00_04 + T05..T09; pending VM P-...23-primary-lowloads)` |
| `L.1.2` | `[xW  B xA]` | 1.00 | `SourceLowLoad10_2752.finalRow_loads_10_19` | — | `neon-1` | `e731462158` | — | opus-e1 (SOUND) | `∀ t : Fin 28, 10 ≤ t.val ∧ t.val < 20 → finalRow t = true (per-load SourceLowLoadT10..T19; pending VM P-...23-primary-lowloads)` |
| `L.1.3` | `[xW  B xA]` | 1.00 | `SourceLowLoad20_2752.finalRow_loads_20_27` | — | `neon-1` | `e731462158` | — | opus-e1 (SOUND) | `∀ t : Fin 28, 20 ≤ t.val → finalRow t = true (per-load SourceLowLoadT20..T27; pending VM P-...23-primary-lowloads)` |
| `L.1.4` | `[xW  B  A]` | 0.25 | `SourceLowBridge2752.finalCertificate_of_rows` | `L.1.1`, `L.1.2`, `L.1.3` | `neon-2` | `4a495fcaa1` | — | — | `finalCertificate = true from per-load finalRow t = true for all t : Fin 28` |
| `L.1.ASM` | `[xW  B  A]` | 0.25 | `SourceLowBridge2752.low_rows_of_final` | `L.1.4` | `neon-2` | `4a495fcaa1` | — | — | `L.1 assembly: CommonPairRows from finalCertificate = true (census 6.1.1)` |
| `L.2.ASM` | `[xW  B  A]` | 0.25 | `SourceLowBridge2752.low_terminal_of_final` | `L.1.4` | `neon-2` | `4a495fcaa1` | — | — | `L.2 assembly: dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 from finalCertificate = true (census 6.1.2-6.1.4)` |
| `L.3.1` | `[xW  B  A]` | 0.75 | `Uniform2752InteriorQuotedAssembly.quoted_slices_75` | — | `neon-2` | `7b82f55c1e` | — | — | `SourceCheck.slices via QuotedSpec.toQuoted (SortedStrings, ZeroSlice, SweepGeometry, TapePrice) on all 75 pairs (census 6.2.2.5)` |
| `L.3.2` | `[ W  B  A]` | 1.00 | `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` | `L.3.3.4` | `carbon-2` | — | — | — | `SourceCheck.first/other PhysicalDate and M13-M16 canonical jointLedgers closure (census 6.2.2.6, 6.2.2.12-13)` |
| `L.3.3.1` | `[xW  B  A]` | 1.00 | `Uniform2752InteriorJointConcreteLayout.firstRank_and_encoding` | — | `opus-b1` | `bd3ad22891` | — | — | `Rank-tagged first-root sites (LargeIdx, SmallIdx), firstRank, and small-marker Encoding (opus-b1-joint-staged)` |
| `L.3.3.2` | `[xW  B  A]` | 1.00 | `Uniform2752InteriorJointHRefLevels.hrefPrices_bill_le` | `L.3.3.1` | `opus-b1` | `bd3ad22891` | — | — | `For q ≤ 28, column bill over i ≤ q bounded by HRef via small, levels, mxOf, and hrefPrices_pay (opus-b1-joint-staged)` |
| `L.3.3.3` | `[xW  B  A]` | 0.75 | `Uniform2752InteriorBandGridBill.grid_bill` | `L.3.3.1` | `opus-b1` | `bd3ad22891` | — | — | `Catalog.grid_bill and InteriorBandGridSweep transfer from model hypotheses to grid bill (opus-b1-joint-staged)` |
| `L.3.3.4` | `[xW  B  A]` | 1.00 | `Uniform2752InteriorJointNontripleCatalog.firstNontriple` | `L.3.3.2`, `L.3.3.3` | `opus-b1` | `bd3ad22891` | — | — | `firstClass_col_mem, classPrices, and firstNontriple column bill bound (opus-b1-joint-staged)` |
| `L.3.4.0` | `[xW  B  A]` | 0.50 | `Uniform2752InteriorPairBridge2752.exactSum_le_of_pairBound` | `L.3.2` | `neon-1` | `b85406219b` | — | — | `cs75_sum = 2220768243, fastJointKernel_eq, pairBound_of_nat, and exactSum_le_of_pairBound bridge (census 6.2.3.1; (k=2,q=4) probe at b85406219b)` |
| `L.3.4.1` | `[ W  B  A]` | 1.00 | `Uniform2752InteriorPairAll75.pairBound_all_75` | `L.3.1`, `L.3.4.0` | — | — | — | — | `Generated 75-pair PairBound fastJointKernel cs75 certificates across all 75 priced pairs (census 6.2.3; sharding pending neon-1 probe)` |
| `L.3.ASM` | `[ W  B  A]` | 0.50 | `Uniform2752InteriorParamIntegrated.interior_joint_bound` | `L.3.1`, `L.3.2`, `L.3.3.4`, `L.3.4.0`, `L.3.4.1` | `carbon-2` | — | — | — | `L.3 assembly: 2^20 * Physical.totalCost Physical.exactRows ≤ 2530580843 (census 6.2)` |
| `L.4.1` | `[xW  B  A]` | 0.75 | `FastEndDP2752.fast_end_dp` | — | `neon-3` | `c37f12d4ff` | — | — | `Zero-table End book8 + List DP replacing 130 Alias29End*/NativeExtraOut* private modules` |
| `L.4.2` | `[xW  B  A]` | 0.75 | `Uniform2753Sides.Sides.cost_eq` | — | `neon-2` | `0f2ed543ee` | — | — | `Zero-table flat-array SidesFastDP{,1,2} replacing 28 Uniform2753SidesG01..G28 private modules` |
| `L.4.3` | `[xW  B  A]` | 0.75 | `Uniform2752LateDirectLow6.low_345_and_6_and_open_weighted` | `L.4.5` | `neon-2` | `0f2ed543ee` | — | — | `Zero-table LateDirectLow{,345,6} + OpenWeightedFastDP replacing 22 ChainPrefixProof private modules` |
| `L.4.4` | `[xW  B  A]` | 0.75 | `Uniform2752LateWeightedRankTables.late_exact_and_rank_tables` | — | `neon-2` | `0f2ed543ee` | — | — | `Zero-table LateExactPrefixAll + LateWeightedRankTables replacing 15 projected-branch private modules` |
| `L.4.5` | `[xW  B  A]` | 0.50 | `Uniform2752NativeChart41Fast.chart41_and_profiles_fast` | `L.4.1` | `neon-2` | `0f2ed543ee` | — | — | `Zero-table NativeChart41Fast (audit41) + LateProfilesFastDP (shapeBound) replacing 2 micro-caches` |
| `L.4.6` | `[xW  B  A]` | 1.00 | `Uniform2752LateProductFastDPProof.late_product_fast_dp` | — | `neon-2` | `0f2ed543ee` | — | — | `Zero-table BoxPoly29 backward-DP (LateProductFastDPCore + FastDPProof; neon-3 latefast-c43 fix @ b12e999b10)` |
| `L.4.ASM` | `[xW  B  A]` | 0.50 | `Uniform2752LatePort.lateSum2752` | `L.4.1`, `L.4.2`, `L.4.3`, `L.4.4`, `L.4.5`, `L.4.6` | `neon-2` | `0f2ed543ee` | — | — | `L.4 assembly: Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144 (census 6.3 / 6.3.2)` |
| `H.1.1` | `[xW  B xA]` | 1.00 | `Uniform2752SweepDirected.sweep_of_directed_check` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `LawBox + 2^200 pure-Nat directed 8-bracket checker over SweepDirected{16,32,64} for all 78 rows (neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.1.2` | `[xW  B xA]` | 0.75 | `Uniform2752SweepTransferGraph.sweep_ready_and_transfer_graph` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `Compressed Sweep{16,32,64}Ready2752, SweepWaveBooks, and computed SweepTransferGraph DAG (neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.1.ASM` | `[xW  B xA]` | 0.75 | `Uniform2752SweepBridge.heavy_sweepRetained` | `H.1.1`, `H.1.2` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.1 assembly: heavyInputs_closed.sweepRetained matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.2.1` | `[xW  B xA]` | 1.00 | `Uniform2752S1bCheckLoadFast.tables_of_load` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `Factored 17 S1bLoad29..45 slabs (51 cells) + ImageStreamCodec2752 compressed S1bLoad*Data (neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.2.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752S1bAll.firstRetained_closed` | `H.2.1` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.2 assembly: heavyInputs_closed.firstRetained matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.3.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752S1bAll.middleRetained_closed` | `H.2.1` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.3 assembly: heavyInputs_closed.middleRetained matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.4.1` | `[xW  B xA]` | 0.75 | `HeavyFinalSlabs0.final_slabs_0_1_2` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `HeavyFinalSlabs{0,1,2} closing 36 ≤ j < 44 for all i+1 < 46 (neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.4.ASM` | `[xW  B xA]` | 0.50 | `HeavyFinalDate2752.finalDate_closed` | `H.4.1` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.4 assembly: heavyInputs_closed.finalDate matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
