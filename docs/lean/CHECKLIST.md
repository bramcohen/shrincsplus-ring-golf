# Lean Proof Checklist (`images2752.Security` & `Certificate`)

> Auto-generated from `docs/lean/checklist.toml` (`stage-ii-v3`) via `python3 -B tools/checklist.py --render`.
> Active auditors: `opus-b1`, `opus-g1`, `opus-e1`, `neon-3`, `astra-w19`, `bramcohen-w8`, `astra-w22`, `astra-w20`, `neon-1`, `astra-w17`, `carbon-3`, `neon-2`, `Codex Cedar`, `Codex-Gates`, `g6r7`.

## Headline: **0 / 134 leaves checked**

Progress is counted **only over leaves** (units of work, ≤ ~1 worker-day each). Groups are for tree organization only and are checked automatically when all their descendant leaves are checked.

| Leaf Bucket | Count | Meaning |
| :--- | ---: | :--- |
| **Checked** | **0** | Written (`sha`) + VM built (`job`, rc 0, no `sorryAx`) + independently audited (`SOUND`) |
| Built (awaiting audit) | 0 | Written + VM built, not yet audited `SOUND` |
| Audited (awaiting VM build) | 113 | Written + audited `SOUND`, VM job not yet recorded |
| Written (awaiting VM + audit) | 7 | Written at a recorded `sha`, neither VM-built nor audited |
| Unwritten | 14 | Not yet written (or only a premise pass-through) |
| **Total leaves** | **134** | Organized under 36 grouping nodes rooted at `CERT` |

## Gates

| Gate | Criterion | Measured | Owner | Status |
| :--- | :--- | :--- | :--- | :---: |
| `GATE.size` | Packaged submission tarball <= 33,554,432 B (32.000 MiB) | Codex Package Audit #560 baseline = 54,094,981 B; g6elm RT-14c v11 proxy on 084990a9ed = 38,903,687 B / 549 entries (5,349,255 B over, size sole failure, under known v11 renamer caveat); neon-3 pack2752 v13 (8d62cda3ff) fixes all 4 astra-w22 v11 soundness bugs, pending fix of g6m42 R3 q_ BitVec/UInt64/Fin & g6m42/g6elm R1 EXTERNAL_NS findings. Merged into bundle-0101e @ 9149130291 beyond 802e893575: neon-2 eebe6c0342 (PairedLowWidthRun*, -194.7 KB R1), 38e26835f2 (Alias29Check07I..28I+bundleOf, -65.8 KB R1), d4bde4c223 (Alias29* SymIr, -54.8 KB R1), a75f07ce4d (RS-75, -46.4 KB R1, SOUND), 6504182b1e (RS-77, -28.6 KB R1), 3940d8211a (OutsideStored*, -26.6 KB R1), a91fb1afec (LateWeighted*, -22.3 KB R1), 76f6321ea8 (RS-71, -21.6 KB R1), ccd9429e26 (Alias29Sections, -15.6 KB R1); neon-3 64cc28a62f (-85.7 KB, SOUND), 5bbde91a12 (SymIrAbbrev2752, -80.9 KB, SOUND), 58eec68711 (-36.6 KB, SOUND), 201031cbc2 (-33.0 KB, SOUND), 0e065a5dad (-29.1 KB, SOUND), f7138635b3 (-18.4 KB, SOUND), 51f0715365 (-15.2 KB, SOUND); carbon-1 56f84b4f48 (-80 KB, SOUND), 45fea885ee (-65 KB, SOUND), f5f76ab8a7 (memw fix); carbon-3 b570bca56a (RS-69+RS-38); be0624f881 reverted at 74bb7d52b6 (memory-gate rule). Queued beyond 9149130291: neon-2 b230d4ed5c (-167.2 KB R1, RSS probe), 4abd56eb6b (PairedHighQ+Bundle, -51.1 KB R1, RSS probe), deaac2942b (RS-74 -38.8 KB R1, SOUND), 9322373923 (-35.0 KB R1), e0948a3183 (RS-72 -27.1 KB R1, RSS probe), 19d63ecd58 (-21.8 KB R1), 9d6247b13d (CompactWindowBank, -18.6 KB R1), 20ce27a309 (RS-78 -16.2 KB R1), 015d75d0fd (-13.8 KB R1); neon-3 9368f71409 (-190.8 KB, SOUND), 0f49a0eb86 (-27.1 KB, SOUND); carbon-2 c43b5f6c05 (RS-47 -76 KB, SOUND) | `g6elm` | **FAIL** |
| `GATE.files` | Packaged submission file count <= 1,000 files | 452 / 1,000 entries (Codex Package Audit #560 with pinned venue checker at packer head a5fa905a93) | `neon-3` | **PASS** |
| `GATE.time` | Full clean Linux build <= 34,500 s wall on 2 CPUs (budget under 36,000 s cap) | RISK: latestandalone2 (0f2ed543ee) hit 3,600 s timeout on FastEndBookSlice00-15; Codex-554 DONE RT-10: bramcohen/fastend-sparse-proof @ 6a5e38f394 builds FastEndSparse9_2752 & FastEndBookSlice00 green on Linux (propext only); neon-1 Pairs75 fast-path (0700bb5d62) merged on bundle-0101e; g6m42 SignLogCapMomentChain2752 parser fix (70fdc87974) verified green on Lean 4.33.1 | `primary` | **FAIL** |
| `GATE.memory` | Peak <= 24 GiB for whole build with lake running 2 jobs (each module <= 11 GiB on Linux) | RISK: six current modules over 11 GiB (astra-w17 list); carbon-1 RL-25 @ ab7efdd562 split ChainRim At0/At10 + SieveBinsData5 (<7.8 GiB est.), RL-39 @ 210540f5ab split FinalPProductEventsV2/FullLowShape4-5/LatestWide into 18 modules (<7.5 GiB est.), and RL-38 @ 633a2fa093 replaced all 21 maxHeartbeats 0 in FastEndSparse9_2752 & FastEndBookSlice00..19 with finite 4000000 | `primary` | **FAIL** |
| `GATE.axioms` | Zero sorryAx, zero forbidden keywords (incl. comments), only standard axioms (propext, Classical.choice, Quot.sound), and skipKernelTC verified off at packaging | ZERO forbidden keywords across all 15,442 closure files (pending VM probes + bundle merge): RT-08 (d18d473570, 0 skipKernelTC/debug.byAsSorry), RL-26 (f758d97a12, 0 sorry/syntax/admit), RL-37 (418f7b5929, 14/14 macros cleared), RS-01 (3281dac22a, 0 implemented_by + 0 Alias29RvTactic elab), RL-36 (7f43e7d91e, 9/9 ChainWarmProofTrace* elabs -> eval%), RL-35 (276217032f, 13/13 ChainRadiusProofJoint*22 + Host elabs -> eval%), RL-50 (worker-n1 DONE: eliminated pack2752 S2 skipKernelTC bypass insertions), pack2752 v6 RA-48 clean (8563cb19bc) (#554) | `opus-b1` | **FAIL** |

## At-Risk / Refuted Leaves (7)

See also [ReaderRouteRisks2752.md](../reduction/ReaderRouteRisks2752.md) for the reader route risk summary.

| Leaf ID | Owner | Module.Theorem | Risk / Refutation |
| :--- | :--- | :--- | :--- |
| `CERT.3.2.6.0` | `neon-1` | `SignLogCapMomentFreshConcrete2752.hfresh_w_concrete` | DEFECT: Lean tactic defect per astra-w20 (conditional SOUND per astra-w17; neon-1 fixing) |
| `CERT.3.2.7.U` | `opus-d1` | `SignLogCapMomentUnread2752.hunread` | RESTRICTED: hunread conditional SOUND (astra-w19, bramcohen-w8) @ b8c7e4d29b; two image gaps open and live-prefix Lean in progress (SignLogScanUnread2752.md) |
| `R.12.1` | `astra-w22` | `ReaderTagLeafProjection2752.key_tree_opening_id` | REFUTED under W (ReaderWinnerOpening2752.md); paper repair in ReaderStartRepair2752.md & ReaderPosteriorLookup2752.md (P/W, action feasibility, Room, digest open) |
| `R.13.2.2` | `astra-w21` | `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` | NOT SOUND (paper): §5.4 literal paidFocusedCalls application (ReaderKernelAudit2752.md; g6r7 repairing, Codex-Gates checking) |
| `R.13.3` | `neon-3` | `ReaderInstalledSuffixBill2752.remainingReaderHypotheses_of_spec` | NOT SOUND (paper): reader C2 default-zero suffixFee counterexample (ReaderRemainingAudit2752.md; g6r7 repairing, Codex-Gates checking) |
| `R.14.1` | `astra-w21` | `ReaderMenuMaskStable2752.concrete_columnLaw` | REFUTED: installedGate.T double write (ReaderColumnInputs2752.md) + L6 whole-cache equality fails under overlay for permitted f.one (ReaderColumnRepair2752.md; carbon-3 falsifier @ 2a746b5cbd confirms Cache.one/pair & Menu.M invariant, whole-cache readOne/readPair 1042/1045 diffs); overlay chain (15 thms) SOUND @ 628abea309; carbon-3 Sec 7.3 @ 7b4577402f conditional SOUND (bramcohen-w8: closes genuine salt only for concrete fiber-aligned pair; posteriorData does not install A_seed; ker_same & remaining column work open) |
| `L.3.2` | `carbon-2` | `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` | NOT SOUND (paper): joint M13 handoff divisibility (valuation 533 vs 427; actual tailExact guard SOUND) & bookOf block 8 selection (JointLedgerDependencyAudit2752.md); carbon-2 repair pushed @ 6d36b31dc2 (audit pending) |

## Unowned Leaves (0)

| Leaf ID | Est (d) | Module.Theorem | Statement |
| :--- | ---: | :--- | :--- |

## Tree View (Groups & Leaves)

- [ ] **`CERT`** *(group: ShrincsGolf.Certificate Alias29.U2752.images2752 (8 fields + assembly) — 0/134 leaves)*
  - [ ] **`CERT.1`** [xW  B xA] `Images2752.images2752_admission` (owner: `main`)
  - [ ] **`CERT.2`** *(group: Certificate.completeness (installed capped path) — 0/6 leaves)*
    - [ ] **`CERT.2.1`** [xW  B xA] `Top2752KeygenTieBudget.keygen_tie_and_budget` (owner: `astra-w20`)
    - [ ] **`CERT.2.2`** [xW  B xA] `Uniform2752KeyFailure.keygen_empty_root_witness` (owner: `astra-w22`)
    - [ ] **`CERT.2.3`** *(group: Issued signing and verification agreement (SignLogComplete2752) — 0/3 leaves)*
      - [ ] **`CERT.2.3.1`** [xW  B xA] `SignLogComplete2752.issued_wire_and_accepts` (owner: `astra-w22`)
      - [ ] **`CERT.2.3.2`** [xW  B xA] `SignLogComplete2752.issued_signing_sound` (owner: `astra-w22`)
      - [ ] **`CERT.2.3.3`** [xW  B xA] `SignLogComplete2752.issued_verify_sound` (owner: `astra-w22`)
    - [ ] **`CERT.2.ASM`** [xW  B xA] `SignLogOwnerComplete2752.images2752_complete_capped` (owner: `astra-w22`) — [seams](../reduction/AssemblyInterfaces2752.md)
  - [ ] **`CERT.3`** *(group: Certificate.compressionBudgets (SignAdaptiveMoment) — 0/30 leaves)*
    - [ ] **`CERT.3.1`** *(group: Keygen compression moment (KeygenAdaptiveMoment) — 0/2 leaves)*
      - [ ] **`CERT.3.1.1`** [xW  B xA] `Top2752KeygenTieFull.tie` (owner: `main`)
      - [ ] **`CERT.3.1.2`** [xW  B xA] `Top2752KeygenTieFull.moment_2752` (owner: `main`)
    - [ ] **`CERT.3.2`** *(group: Sign compression moment (neon-1 moment78, census 7.8) — 0/27 leaves)*
      - [ ] **`CERT.3.2.1`** [xW  B xA] `SignLogCapMoment2752.continuation_room_and_rate` (owner: `neon-1`)
      - [ ] **`CERT.3.2.2`** [xW  B xA] `SignLogCapMomentSetup2752.setup_of_builder_scan` (owner: `neon-1`)
      - [ ] **`CERT.3.2.3`** [xW  B xA] `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` (owner: `neon-1`)
      - [ ] **`CERT.3.2.4`** [xW  B xA] `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` (owner: `neon-1`)
      - [ ] **`CERT.3.2.5`** [xW  B xA] `SignLogCapMomentReplay2752.shared_of_unread` (owner: `neon-1`)
      - [ ] **`CERT.3.2.6`** *(group: hfresh_w fresh quote bound (sheet15Flow bridge + hstage0..3 + coupling leaves, census 7.8.5.5.1-4 + 7.8.7) — 0/10 leaves)*
        - [ ] **`CERT.3.2.6.0`** [xW  B  A] **[AT RISK]** `SignLogCapMomentFreshConcrete2752.hfresh_w_concrete` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.1`** [xW  B xA] `SignLogCapMomentStages2752.hstage0_of_coupling` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.2`** [xW  B xA] `SignLogCapMomentStages2752.hstage1_of_coupling` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.3`** [xW  B xA] `SignLogCapMomentStages2752.hstage2_of_coupling` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.4`** [xW  B xA] `SignLogCapMomentStages2752.hstage3_of_coupling` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.H`** [xW  B xA] `SignLogCapMomentCoupling2752.hhard_4stages` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.B`** [xW  B xA] `SignLogCapMomentCoupling2752.hbad` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.F`** [xW  B xA] `SignLogCapMomentCoupling2752.hfail` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.S`** [xW  B xA] `SignLogCapMomentCoupling2752.hstop` (owner: `neon-1`)
        - [ ] **`CERT.3.2.6.C`** [xW  B xA] `SignLogCapMomentCoupling2752.hcouple_4stages` (owner: `carbon-1`)
      - [ ] **`CERT.3.2.7`** *(group: hshared_s prefix price & closing-transition leaves (census 7.8.6.1-3) — 0/4 leaves)*
        - [ ] **`CERT.3.2.7.0`** [ W  B  A] `SignLogCapMomentShared2752.hshared_s_prefix_price` (owner: `opus-d1`)
        - [ ] **`CERT.3.2.7.C`** [xW  B xA] `SignLogCapMomentClosing2752.closing_concrete` (owner: `astra-w20`)
        - [ ] **`CERT.3.2.7.K`** [xW  B xA] `SignLogCapMomentKey2752.hkey` (owner: `opus-d1`)
        - [ ] **`CERT.3.2.7.U`** [xW  B  A] **[AT RISK]** `SignLogCapMomentUnread2752.hunread` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.CH`** [xW  B xA] `SignLogCapMomentChain2752.stage_chain_fiber` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.R`** [xW  B xA] `SignLogCapMomentReach2752.fixedSegment_reach` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.K`** [xW  B xA] `SignLogCapMomentPrefix2752.keyed_trace_wiring` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.K2`** [xW  B xA] `SignLogCapMomentTraceData2752.witness_at_tree0_mark0` (owner: `astra-w20`)
      - [ ] **`CERT.3.2.T`** [xW  B xA] `SignLogCapMomentTrace2752.concrete_signing_trace_partition` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.8`** [xW  B xA] `SignLogCapMomentSetup2752.dominates_7_8_3_5` (owner: `opus-d1`)
      - [ ] **`CERT.3.2.9`** [xW  B xA] `SignLogCapMomentLift2752.sign_price_le_2_16` (owner: `neon-1`)
      - [ ] **`CERT.3.2.ASM`** [xW  B xA] `SignLogCapMomentLift2752.sign_price_of_msg_traces` (owner: `neon-1`) — [seams](../reduction/AssemblyInterfaces2752.md)
    - [ ] **`CERT.3.ASM`** [xW  B xA] `SignAdaptiveMoment2752.images2752_compressionBudgets` (owner: `neon-3`) — [seams](../reduction/AssemblyInterfaces2752.md)
  - [ ] **`CERT.4`** [xW  B xA] `VerifierLimits2752.limits_proved` (owner: `main`)
  - [ ] **`CERT.5`** [xW  B xA] `VerifierLimits2752.limits_proved` (owner: `main`)
  - [ ] **`CERT.6`** [xW  B xA] `VerifierLimits2752.limits_proved` (owner: `main`)
  - [ ] **`CERT.7`** *(group: Certificate.security (Uniform2752FinalAssembly2752: 22 inputs + size-chain) — 0/77 leaves)*
    - [ ] **`R`** *(group: ReaderInputs (14 inputs of FinalAssembly2752) — 0/43 leaves)*
      - [ ] **`R.1`** [xW  B xA] `SignLogInstalledGridScope2752.scope_log` (owner: `neon-2`)
      - [ ] **`R.2`** [xW  B xA] `ReaderPaidCylinder2752.reader_ft` (owner: `neon-2`)
      - [ ] **`R.3`** [xW  B xA] `ReaderPaidCylinder2752.reader_fs` (owner: `neon-2`)
      - [ ] **`R.4`** [xW  B xA] `ReaderPaidCylinder2752.reader_fb` (owner: `neon-2`)
      - [ ] **`R.5`** [xW  B xA] `ReaderPaidCylinder2752.reader_fo` (owner: `neon-2`)
      - [ ] **`R.6`** [xW  B xA] `Uniform2752ReaderInputs2752.reader_rows` (owner: `neon-2`)
      - [ ] **`R.7`** [xW  B xA] `Uniform2752ReaderLogRecord.reader_factors` (owner: `neon-1`)
      - [ ] **`R.8`** [xW  B xA] `ReaderForwardLeaves2752.tagInputs2752` (owner: `neon-2`)
      - [ ] **`R.9`** [xW  B xA] `Uniform2752ReaderPartialAssembly2752.TagInputs.rep_tags` (owner: `neon-2`)
      - [ ] **`R.10`** [xW  B xA] `Uniform2752ReaderPartialAssembly2752.TagInputs.hu` (owner: `neon-2`)
      - [ ] **`R.11`** [xW  B xA] `Uniform2752ReaderPartialAssembly2752.TagInputs.full` (owner: `neon-2`)
      - [ ] **`R.12`** *(group: Installed source + TagLeafProjection constructed together before S (g6r7 math, astra-w22 Lean) — 0/6 leaves)*
        - [ ] **`R.12.1`** [ W  B  A] **[AT RISK]** `ReaderTagLeafProjection2752.key_tree_opening_id` (owner: `astra-w22`)
        - [ ] **`R.12.2`** [ W  B  A] `ReaderTagLeafProjection2752.pw_consistency` (owner: `astra-w22`)
        - [ ] **`R.12.3`** [ W  B  A] `ReaderTagLeafProjection2752.action_feasibility` (owner: `astra-w22`)
        - [ ] **`R.12.4`** [ W  B  A] `ReaderTagLeafProjection2752.balance_condition` (owner: `astra-w22`)
        - [ ] **`R.12.5`** [ W  B  A] `ReaderTagLeafProjection2752.mark_coverage` (owner: `astra-w22`)
        - [ ] **`R.12.ASM`** [ W  B  A] `ReaderTagLeafProjection2752.installed_source_and_projection` (owner: `astra-w22`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`R.13`** *(group: ReaderInputs.bounds (boundsOpenOfInputs, census 1.1.1.13) — 0/23 leaves)*
        - [ ] **`R.13.1`** [xW  B xA] `ReaderConcretePopulation2752.ConcretePopulationSpec.count` (owner: `neon-2`)
        - [ ] **`R.13.2`** *(group: Concrete selector, posterior kernel, and rowCount (K0-K2) — 0/2 leaves)*
          - [ ] **`R.13.2.1`** [xW  B xA] `ReaderConcreteKernel2752.DecodedKernel.fiberEquiv` (owner: `astra-w21`)
          - [ ] **`R.13.2.2`** [ W  B  A] **[AT RISK]** `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` (owner: `astra-w21`)
        - [ ] **`R.13.3`** [xW  B xA] **[AT RISK]** `ReaderInstalledSuffixBill2752.remainingReaderHypotheses_of_spec` (owner: `neon-3`)
        - [ ] **`R.13.4`** *(group: Step agreement & IssuedEvidence on S.back (census 4.5) — 0/4 leaves)*
          - [ ] **`R.13.4.1`** [xW  B xA] `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` (owner: `neon-2`)
          - [ ] **`R.13.4.2`** [xW  B xA] `ReaderMaskAccepted2752.maskExcludes_of_stageFailure` (owner: `neon-3`)
          - [ ] **`R.13.4.3`** [xW  B xA] `Uniform2752NonceProducedAgreement2752.issuedEvidence_of_direct` (owner: `neon-3`)
          - [ ] **`R.13.4.4`** [xW  B xA] `Uniform2752NonceWinnerEvidence.winnerEvidence` (owner: `astra-w23`)
        - [ ] **`R.13.5`** *(group: Concrete GD walk, gates, and live fees (census 4.4) — 0/2 leaves)*
          - [ ] **`R.13.5.1`** [xW  B xA] `ReaderInstalledWalkGates2752.concrete_gd_walk_and_gates` (owner: `neon-3`)
          - [ ] **`R.13.5.2`** [xW  B xA] `ReaderInstalledLiveFees2752.installed_budget` (owner: `neon-3`)
        - [ ] **`R.13.6`** *(group: Row charges, hit bounds, and pointwise budget (census 4.7) — 0/2 leaves)*
          - [ ] **`R.13.6.1`** [ W  B  A] `ReaderRowCharges2752.hit_dq_mid_up_j_bounds` (owner: `astra-w22`)
          - [ ] **`R.13.6.2`** [ W  B  A] `ReaderRowCharges2752.mass_transfer_and_pointwise_budget` (owner: `astra-w22`)
        - [ ] **`R.13.7`** [ W  B  A] `Uniform2752NonceInstalledPopulation2752.grid_population_residuals` (owner: `astra-w23`)
        - [ ] **`R.13.8`** *(group: Bundle E (9.*) replay & cell-measure obligations feeding gridBounds_of_place_pop — 0/9 leaves)*
          - [ ] **`R.13.8.1`** [ W  B  A] `ReaderPopulation2752.gridBounds_of_place_pop` (owner: `opus-g1`)
          - [ ] **`R.13.8.2`** [xW  B xA] `ReaderReceiptOrders2752.Receipt.At.orders` (owner: `opus-g1`)
          - [ ] **`R.13.8.4`** *(group: Bundle E (9.3) offerCarry, Offered -> EligiblePaid, and PaidInactiveSuccess — 0/4 leaves)*
            - [ ] **`R.9.3.A`** [xW  B xA] `Uniform2752NonceMemberCarry.paidCells_offer` (owner: `opus-g1`)
            - [ ] **`R.9.3.B`** [xW  B xA] `Uniform2752NoncePaidInactive.offered_to_eligiblePaid` (owner: `opus-g1`)
            - [ ] **`R.9.3.C`** [xW  B xA] `Uniform2752NoncePaidInactive.paidInactiveSuccess` (owner: `astra-w23`)
            - [ ] **`R.5.4.3.3.7`** [xW  B xA] `Uniform2752NonceNormalizedStart.deterministic_normalized_observation` (owner: `astra-w23`)
          - [ ] **`R.13.8.5`** [xW  B xA] `ReaderSelectedReplay2752.selectedReplay` (owner: `opus-g1`)
          - [ ] **`R.13.8.6`** [xW  B xA] `Uniform2752NonceBuilderAcross.builderAcross` (owner: `opus-g1`)
          - [ ] **`R.13.8.7`** [xW  B xA] `ReaderRowGate2752.row_families` (owner: `opus-g1`)
        - [ ] **`R.13.ASM`** [xW  B xA] `Uniform2752ReaderInputs2752.boundsOpenOfInputs` (owner: `neon-2`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`R.14`** *(group: ReaderInputs.transfer (ConcretePopulationSpec.transfer, census 1.1.1.14) — 0/3 leaves)*
        - [ ] **`R.14.1`** [ W  B  A] **[AT RISK]** `ReaderMenuMaskStable2752.concrete_columnLaw` (owner: `astra-w21`)
        - [ ] **`R.14.2`** [xW  B xA] `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` (owner: `neon-2`)
        - [ ] **`R.14.ASM`** [xW  B xA] `ReaderConcretePopulation2752.ConcretePopulationSpec.transfer` (owner: `neon-2`) — [seams](../reduction/AssemblyInterfaces2752.md)
    - [ ] **`L`** *(group: LowInputs (4 inputs of FinalAssembly2752) — 0/22 leaves)*
      - [ ] **`L.1`** *(group: LowInputs.rows (CommonPairRows via finalCertificate) — 0/5 leaves)*
        - [ ] **`L.1.1`** [xW  B xA] `SourceLowLoad06_2752.finalRow_loads_00_09` (owner: `neon-1`)
        - [ ] **`L.1.2`** [xW  B xA] `SourceLowLoad10_2752.finalRow_loads_10_19` (owner: `neon-1`)
        - [ ] **`L.1.3`** [xW  B xA] `SourceLowLoad20_2752.finalRow_loads_20_27` (owner: `neon-1`)
        - [ ] **`L.1.4`** [xW  B xA] `SourceLowBridge2752.finalCertificate_of_rows` (owner: `neon-2`)
        - [ ] **`L.1.ASM`** [xW  B xA] `SourceLowBridge2752.low_rows_of_final` (owner: `neon-2`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`L.2`** *(group: LowInputs.terminal (naturalDeck dutyPrice via finalCertificate) — 0/1 leaves)*
        - [ ] **`L.2.ASM`** [xW  B xA] `SourceLowBridge2752.low_terminal_of_final` (owner: `neon-2`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`L.3`** *(group: LowInputs.joint (Interior joint bound, census 6.2) — 0/9 leaves)*
        - [ ] **`L.3.1`** [xW  B xA] `Uniform2752InteriorQuotedAssembly.QuotedSpec.toSlices` (owner: `neon-2`)
        - [ ] **`L.3.2`** [xW  B  A] **[AT RISK]** `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` (owner: `carbon-2`)
        - [ ] **`L.3.3`** *(group: Joint nontriple catalog & HRef levels (opus-b1-joint-staged bd3ad22891) — 0/4 leaves)*
          - [ ] **`L.3.3.1`** [xW  B xA] `Uniform2752InteriorJointConcreteLayout.smallEncoding` (owner: `opus-b1`)
          - [ ] **`L.3.3.2`** [xW  B xA] `Uniform2752InteriorJointHRefLevels.hrefPrices_bill_le` (owner: `opus-b1`)
          - [ ] **`L.3.3.3`** [xW  B xA] `Uniform2752InteriorBandGridBill.Catalog.grid_bill` (owner: `opus-b1`)
          - [ ] **`L.3.3.4`** [xW  B xA] `Uniform2752InteriorJointNontripleCatalog.firstNontriple` (owner: `opus-b1`)
        - [ ] **`L.3.4`** *(group: Interior exact sum bound across 75 priced pairs (census 6.2.3) — 0/2 leaves)*
          - [ ] **`L.3.4.0`** [xW  B xA] `Uniform2752InteriorPairBridge2752.exactSum_le_of_pairBound` (owner: `neon-1`)
          - [ ] **`L.3.4.1`** [xW  B xA] `Uniform2752InteriorPairAll75.pairBound_all_75` (owner: `astra-w22`)
        - [ ] **`L.3.ASM`** [xW  B xA] `Uniform2752CertificateJoint.interior_joint_bound` (owner: `carbon-2`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`L.4`** *(group: LowInputs.late (lateSum2752 standalone, census 6.3) — 0/7 leaves)*
        - [ ] **`L.4.1`** [xW  B  A] `FastEndDP2752.dpFull_eq` (owner: `neon-3`)
        - [ ] **`L.4.2`** [xW  B xA] `Uniform2753Sides.Sides.cost_eq` (owner: `neon-2`)
        - [ ] **`L.4.3`** [xW  B xA] `Uniform2752LateDirectLow6.Low.low_6` (owner: `neon-2`)
        - [ ] **`L.4.4`** [xW  B xA] `Uniform2752LateWeightedRankTables.checked0` (owner: `neon-2`)
        - [ ] **`L.4.5`** [xW  B xA] `Uniform2752NativeChart41Fast.audit41` (owner: `neon-2`)
        - [ ] **`L.4.6`** [xW  B  A] `Uniform2752LateProductFastDP.weightedIncompleteFastDP` (owner: `neon-2`)
        - [ ] **`L.4.ASM`** [xW  B xA] `Uniform2752LatePort.lateSum2752` (owner: `neon-2`) — [seams](../reduction/AssemblyInterfaces2752.md)
    - [ ] **`H`** *(group: HeavyInputs (4 inputs of FinalAssembly2752) — 0/8 leaves)*
      - [ ] **`H.1`** *(group: HeavyInputs.sweepRetained (census 3.1) — 0/3 leaves)*
        - [ ] **`H.1.1`** [xW  B xA] `Uniform2752SweepDirected.sweep_of_directed_check` (owner: `neon-1`)
        - [ ] **`H.1.2`** [xW  B xA] `Uniform2752SweepTransferGraph.sweep_ready_and_transfer_graph` (owner: `neon-1`)
        - [ ] **`H.1.ASM`** [xW  B xA] `Uniform2752HeavyInputs2752.heavyInputs_closed` (owner: `neon-1`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`H.2`** *(group: HeavyInputs.firstRetained (census 3.2) — 0/2 leaves)*
        - [ ] **`H.2.1`** [xW  B xA] `Uniform2752S1bCheckFast.CheckLoadFast.tables_of_load` (owner: `neon-1`)
        - [ ] **`H.2.ASM`** [xW  B xA] `Uniform2752S1bAll.firstRetained_closed` (owner: `neon-1`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`H.3`** *(group: HeavyInputs.middleRetained (census 3.3) — 0/1 leaves)*
        - [ ] **`H.3.ASM`** [xW  B xA] `Uniform2752S1bAll.middleRetained_closed` (owner: `neon-1`) — [seams](../reduction/AssemblyInterfaces2752.md)
      - [ ] **`H.4`** *(group: HeavyInputs.finalDate (census 3.4) — 0/2 leaves)*
        - [ ] **`H.4.1`** [xW  B xA] `HeavyFinalSlabs0.final_slabs_0_1_2` (owner: `neon-1`)
        - [ ] **`H.4.ASM`** [xW  B xA] `HeavyFinalDate2752.finalDate_closed` (owner: `neon-1`) — [seams](../reduction/AssemblyInterfaces2752.md)
    - [ ] **`S`** *(group: int3 size-chain modules consumed by SecurityClose2752 — 0/3 leaves)*
      - [ ] **`S.1`** [xW  B xA] `Alias29CachedRows.readRows` (owner: `neon-3`)
      - [ ] **`S.2`** [xW  B xA] `Uniform2754ReplayVerified15.route15` (owner: `neon-3`)
      - [ ] **`S.3`** [xW  B xA] `ShrinkTrim2752.chainZip` (owner: `neon-3`)
    - [ ] **`CERT.7.ASM`** [xW  B xA] `Uniform2752FinalAssembly2752.images2752_security_of_inputs` (owner: `primary`) — [seams](../reduction/AssemblyInterfaces2752.md)
  - [ ] **`CERT.8`** *(group: Certificate.termination (SignLogCapTotalTermination2752) — 0/16 leaves)*
    - [ ] **`CERT.8.1`** [xW  B xA] `Top2752KeygenTieFull.keygen_cycles_2752` (owner: `astra-w22`)
    - [ ] **`CERT.8.2`** *(group: Sign termination & owner walk (census 7.7) — 0/13 leaves)*
      - [ ] **`CERT.8.2.1`** [xW  B xA] `Top2752KeygenTieFull.keyEvidence` (owner: `main`)
      - [ ] **`CERT.8.2.2`** [xW  B xA] `SignLogCapWalkOfferLeft2752.holds_initial` (owner: `opus-b1`)
      - [ ] **`CERT.8.2.3`** *(group: Owner walk Live invariant (4 Lean modules by opus-b1; carbon-3 paper) — 0/4 leaves)*
        - [ ] **`CERT.8.2.3.1`** [xW  B xA] `SignLogCapWalkAccount2752.owner_spine_and_point` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.3.2`** [xW  B xA] `SignLogCapWalkLive2752.state_inv_and_frame_transport` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.3.3`** [xW  B xA] `SignLogCapWalkRootSweep2752.root_sweep_preserves_state_inv` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.3.4`** [xW  B  A] `SignLogCapWalkInit2752.live_at_initial_and_budget_hook` (owner: `Codex Cedar`)
      - [ ] **`CERT.8.2.4`** *(group: Owner walk local edges by cut group (opus-b1) — 0/6 leaves)*
        - [ ] **`CERT.8.2.4.1`** [xW  B xA] `SignLogCapWalkEdgeSeekTip2752.edge_seek` (owner: `neon-3`)
        - [ ] **`CERT.8.2.4.2`** [xW  B xA] `SignLogCapWalkEdgeScan2752.edge_nonrootScan_and_down` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.4.3`** [xW  B xA] `SignLogCapWalkEdgePair2752.edge_pair_deep` (owner: `neon-3`)
        - [ ] **`CERT.8.2.4.4`** [xW  B xA] `SignLogCapWalkEdgePair2752.edge_pair_indexed` (owner: `neon-3`)
        - [ ] **`CERT.8.2.4.5`** [xW  B xA] `SignLogCapWalkEdgeRoot2752.edge_root_and_childBack` (owner: `opus-b1`)
        - [ ] **`CERT.8.2.4.6`** [xW  B xA] `SignLogCapWalkEdgeOffer2752.edge_atOffer_paid_and_empty` (owner: `neon-3`)
      - [ ] **`CERT.8.2.ASM`** [xW  B  A] `Uniform2752CertificateOwnerWalk.installed_owner_walk` (owner: `Codex Cedar`) — [seams](../reduction/AssemblyInterfaces2752.md)
    - [ ] **`CERT.8.3`** [xW  B xA] `VerifierLimits2752.limits_proved` (owner: `main`)
    - [ ] **`CERT.8.ASM`** [xW  B xA] `SignLogCapTotalTermination2752.termination_of_walk` (owner: `opus-b1`) — [seams](../reduction/AssemblyInterfaces2752.md)
  - [ ] **`CERT.ASM`** [ W  B  A] `Uniform2752Certificate2752.images2752_certificate` (owner: `g6m42`) — [seams](../reduction/AssemblyInterfaces2752.md)

## Full Leaf Table

| Leaf ID | Boxes | Est (d) | Module.Theorem | Premise Leaves | Owner | SHA | Job | Auditor / Verdict | Statement |
| :--- | :---: | ---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `CERT.ASM` | `[ W  B  A]` | 0.25 | `Uniform2752Certificate2752.images2752_certificate` | `CERT.1`, `CERT.2.ASM`, `CERT.3.ASM`, `CERT.4`, `CERT.5`, `CERT.6`, `CERT.7.ASM`, `CERT.8.ASM` | `g6m42` | — | — | — | `CERT assembly: ∃ C, ShrincsGolf.Certificate Alias29.U2752.images2752 C (unwritten, target module missing per AssemblyInterfaces2752.md; #604)` |
| `CERT.1` | `[xW  B xA]` | 0.25 | `Images2752.images2752_admission` | — | `main` | `392d492523` | — | astra-w19 (SOUND) | `Alias29.U2752.images2752.Admission (SOUND: astra-w19, neon-2)` |
| `CERT.4` | `[xW  B xA]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | bramcohen-w8 (SOUND) | `Alias29.U2752.images2752.VerificationCycles 502029 (via VerifierLimits2752.limits_proved, unconditional for any kg sg; SOUND: bramcohen-w8, astra-w17, astra-w22, neon-1, astra-w20)` |
| `CERT.5` | `[xW  B xA]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | bramcohen-w8 (SOUND) | `502029 <= Alias29.U2752.images2752.sizes.signature * ShrincsGolf.VERIFICATION_CYCLES_PER_BYTE (via VerifierLimits2752.limits_proved; SOUND: bramcohen-w8, astra-w17, astra-w22, neon-1, astra-w20)` |
| `CERT.6` | `[xW  B xA]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | bramcohen-w8 (SOUND) | `Alias29.U2752.images2752.VerificationCompressionLimit (via VerifierLimits2752.limits_proved; SOUND: bramcohen-w8, astra-w17, astra-w22, neon-1, astra-w20)` |
| `CERT.2.1` | `[xW  B xA]` | 1.00 | `Top2752KeygenTieBudget.keygen_tie_and_budget` | — | `astra-w20` | `9dae67435a` | — | neon-2 (SOUND) | `∃ b, b.bound < CYCLE_LIMIT ∧ (∀ sk, ∃ T : KeygenTie.Tie sk, KeygenTie.budgetOf T = b ∧ T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK)) (astra-w20 @ 9dae67435a on bundle-0101e; SOUND: neon-2)` |
| `CERT.2.2` | `[xW  B xA]` | 1.00 | `Uniform2752KeyFailure.keygen_empty_root_witness` | `CERT.2.1` | `astra-w22` | `dedf8776f6` | — | astra-w19 (SOUND) | `∀ sk, ∃ (D : Finset Query) (x : ∀ j : Site, Draw (D → BitVec 256) j), footprint (liftM (KeygenTie.plan.lost sk)) ⊆ D ∧ (∀ g, evalWithAnswerFn (extend D ∅ g) (KeygenTie.plan.tree sk) = none → EmptyRoot x g)` |
| `CERT.2.3.1` | `[xW  B xA]` | 0.50 | `SignLogComplete2752.issued_wire_and_accepts` | — | `astra-w22` | `dedf8776f6` | — | astra-w19 (SOUND) | `Concrete Issued.Wire images2752.sizes.signature Salt Body, query : Message → Salt → Query, and accepts predicate` |
| `CERT.2.3.2` | `[xW  B xA]` | 1.00 | `SignLogComplete2752.issued_signing_sound` | `CERT.2.3.1` | `astra-w22` | `dedf8776f6` | — | astra-w19 (SOUND) | `∀ h sk m pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk → Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) fuel slots` |
| `CERT.2.3.3` | `[xW  B xA]` | 1.00 | `SignLogComplete2752.issued_verify_sound` | `CERT.2.3.1` | `astra-w22` | `dedf8776f6` | — | astra-w19 (SOUND) | `∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk)` |
| `CERT.2.ASM` | `[xW  B xA]` | 0.50 | `SignLogOwnerComplete2752.images2752_complete_capped` | `CERT.2.1`, `CERT.2.2`, `CERT.2.3.2`, `CERT.2.3.3` | `astra-w22` | `7a48330966` | — | astra-w19 (SOUND) | `CERT.2 assembly: Alias29.U2752.images2752.Completeness via installed capped-rows path images2752_complete_capped (SignLogCappedCrosswalk2752.md; AssemblyInterfaces2752.md: FITS; 5e2577d36a & 7a48330966; SOUND by astra-w19, neon-1, astra-w20, astra-w17, opus-e1, neon-3, carbon-3, neon-2)` |
| `CERT.3.1.1` | `[xW  B xA]` | 0.50 | `Top2752KeygenTieFull.tie` | — | `main` | `2a821cebe9` | — | astra-w19 (SOUND) | `KeygenTie.tie, tie_hm, and tie_fits unconditionally on main (Top2752KeygenTieFull:86-116)` |
| `CERT.3.1.2` | `[xW  B xA]` | 0.50 | `Top2752KeygenTieFull.moment_2752` | `CERT.3.1.1` | `main` | `2a821cebe9` | — | astra-w19 (SOUND) | `∀ sk : SecretKey, images2752.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER (Top2752KeygenTieFull:119; equiv Adaptive.price ≤ 2^16 via SignAdaptiveMoment:77)` |
| `CERT.3.2.1` | `[xW  B xA]` | 0.50 | `SignLogCapMoment2752.continuation_room_and_rate` | — | `neon-1` | `1069169216` | — | neon-3 (SOUND) | `(20324 : ℝ) ≤ value2752 ∧ lower_rate ∧ tree_rate (census 7.8.1-7.8.2; SOUND: neon-3, neon-2)` |
| `CERT.3.2.2` | `[xW  B xA]` | 1.00 | `SignLogCapMomentSetup2752.setup_of_builder_scan` | `CERT.3.2.1`, `CERT.3.2.8`, `CERT.3.2.R` | `neon-1` | `1069169216` | — | neon-3 (SOUND) | `Signing trace block count setup: compBlocks_eq_listBlocks, setup_of_builder_scan, terminal_of_guard, frozen_of_segments (census 7.8.3, C1 fixed)` |
| `CERT.3.2.3` | `[xW  B xA]` | 1.00 | `SignLogCapMomentStageLaws2752.stage_laws_and_sheet_inner` | `CERT.3.2.2`, `CERT.3.2.6.0`, `CERT.3.2.R` | `neon-1` | `2b597bf710` | — | opus-e1 (SOUND) | `Stage recurrence fiber law, width_affine_cap, ownerCost/ht0/ht1_sheetInner, skip_of_unread (census 7.8.5 / 7.8.5.5; M-1 lift SignLogCapMomentLift2752 SOUND by opus-e1 @ 2b597bf710, consumes hfresh_w)` |
| `CERT.3.2.4` | `[xW  B xA]` | 1.00 | `SignLogCapMomentTranscript2752.fiber_skip_and_fresh_le` | `CERT.3.2.2` | `neon-1` | `1069169216` | — | neon-3 (SOUND) | `Transcript conditioning: scan_not_mem_before, expect_fiber_unread, fiber_skip_le, fiber_fresh_le (census 7.8.5.6*)` |
| `CERT.3.2.5` | `[xW  B xA]` | 1.00 | `SignLogCapMomentReplay2752.shared_of_unread` | `CERT.3.2.3`, `CERT.3.2.4`, `CERT.3.2.7.0` | `neon-1` | `2b597bf710` | — | opus-e1 (SOUND) | `Replay stratum witness and shared_of_unread moment transfer (census 7.8.6; M-1 lift SignLogCapMomentLift2752 SOUND by opus-e1 @ 2b597bf710, consumes hshared_s)` |
| `CERT.3.2.6.0` | `[xW  B  A]` | 0.75 | `SignLogCapMomentFreshConcrete2752.hfresh_w_concrete` | `CERT.3.2.1`, `CERT.3.2.K`, `CERT.3.2.CH`, `CERT.3.2.6.S`, `CERT.3.2.6.1`, `CERT.3.2.6.2`, `CERT.3.2.6.3`, `CERT.3.2.6.4` | `neon-1` | `6f82967f2b` | — | — | `sheet15Flow bridge, hfresh_w_concrete (neon-1 @ 6f82967f2b / b3a4551ff4; AssemblyInterfaces2752.md: MISMATCH at 4c3706104e, FITS-WITH at b3a4551ff4 keyed port; conditional SOUND per astra-w17, Lean tactic defect per astra-w20, neon-1 fixing; HTPrice @ 4ef7cfb19e PASSED)` |
| `CERT.3.2.6.1` | `[xW  B xA]` | 1.00 | `SignLogCapMomentStages2752.hstage0_of_coupling` | `CERT.3.2.1`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | astra-w22 (SOUND) | `Stage 0 search-array coupling reduction (neon-1 @ 4c3706104e; census 7.8.5.5.1; SOUND: astra-w20, astra-w22, carbon-3)` |
| `CERT.3.2.6.2` | `[xW  B xA]` | 1.00 | `SignLogCapMomentStages2752.hstage1_of_coupling` | `CERT.3.2.1`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | astra-w22 (SOUND) | `Stage 1 search-array coupling reduction (neon-1 @ 4c3706104e; census 7.8.5.5.2; SOUND: astra-w20, astra-w22, carbon-3; HTStageAudit 6/6 SOUND @ edbf8aad19)` |
| `CERT.3.2.6.3` | `[xW  B xA]` | 1.00 | `SignLogCapMomentStages2752.hstage2_of_coupling` | `CERT.3.2.1`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | astra-w22 (SOUND) | `Stage 2 search-array coupling reduction (neon-1 @ 4c3706104e; census 7.8.5.5.3; SOUND: astra-w20, astra-w22, carbon-3)` |
| `CERT.3.2.6.4` | `[xW  B xA]` | 1.00 | `SignLogCapMomentStages2752.hstage3_of_coupling` | `CERT.3.2.1`, `CERT.3.2.K`, `CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `CERT.3.2.6.S`, `CERT.3.2.6.C` | `neon-1` | `4c3706104e` | — | astra-w22 (SOUND) | `Stage 3 search-array coupling reduction (neon-1 @ 4c3706104e; hsub needs CERT.3.2.K; census 7.8.5.5.4 + 7.8.7; SOUND: astra-w20, astra-w22, carbon-3)` |
| `CERT.3.2.6.H` | `[xW  B xA]` | 1.00 | `SignLogCapMomentCoupling2752.hhard_4stages` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hhard (4 stages) feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.B` | `[xW  B xA]` | 0.75 | `SignLogCapMomentCoupling2752.hbad` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hbad feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.F` | `[xW  B xA]` | 0.75 | `SignLogCapMomentCoupling2752.hfail` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hfail feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.S` | `[xW  B xA]` | 0.75 | `SignLogCapMomentCoupling2752.hstop` | — | `neon-1` | `829402f992` | — | neon-3 (SOUND) | `hstop feeding hstage0..3 _of_coupling reductions (neon-1 @ 829402f992, no premises; pending VM P-...13 bundle0101b)` |
| `CERT.3.2.6.C` | `[xW  B xA]` | 1.00 | `SignLogCapMomentCoupling2752.hcouple_4stages` | — | `carbon-1` | `44d0f663f2` | — | neon-2 (SOUND) | `hcouple (4 stages; carbon-1 RL-10 Lean pushed @ 44d0f663f2, paper repair @ 7b9fc1e3cd replay PASS; RA-36 SOUND: neon-2)` |
| `CERT.3.2.K` | `[xW  B xA]` | 0.75 | `SignLogCapMomentPrefix2752.keyed_trace_wiring` | `CERT.3.2.K2` | `opus-d1` | `1e4f735758` | — | neon-3 (SOUND) | `Keyed instantiation wiring under keygen (tree0, mark0) conditioning resolving M1-1 (opus-d1 @ 1e4f735758)` |
| `CERT.3.2.K2` | `[xW  B xA]` | 1.00 | `SignLogCapMomentTraceData2752.witness_at_tree0_mark0` | `CERT.8.2.ASM` | `astra-w20` | `aa9601c442` | — | bramcohen-w8 (SOUND) | `Witness holds at (tree0 sk m kv, mark0 sk kv) across each keyView class (witness_at_tree0_mark0, keyed_top_const, 18 theorems; astra-w20-cert-k2 @ aa9601c442; build pending)` |
| `CERT.3.2.CH` | `[xW  B xA]` | 1.00 | `SignLogCapMomentChain2752.stage_chain_fiber` | `CERT.3.2.1` | `opus-d1` | `2cb5cf89f8` | — | neon-3 (SOUND) | `Generic stage_chain_fiber plus concrete stage-end times and keyRead wiring (opus-d1 @ 2cb5cf89f8, Mathlib only, one-file rc 0)` |
| `CERT.3.2.R` | `[xW  B xA]` | 1.00 | `SignLogCapMomentReach2752.fixedSegment_reach` | — | `opus-d1` | `2b454046cc` | — | neon-3 (SOUND) | `FixedSegment.reach run-transfer lemma feeding 3.2.2, 3.2.3, and 3.2.7 (opus-d1 @ 2b454046cc, no premises, one-file rc 0)` |
| `CERT.3.2.7.0` | `[ W  B  A]` | 1.00 | `SignLogCapMomentShared2752.hshared_s_prefix_price` | `CERT.3.2.1`, `CERT.3.2.R`, `CERT.3.2.CH`, `CERT.3.2.7.C`, `CERT.3.2.7.K`, `CERT.3.2.7.U` | `opus-d1` | — | — | — | `hshared_s prefix price assembly (hshared_kind @ 1e4f735758; NextCut & Tail reducers @ 95bc1a8e85 Codex-Gates conditional SOUND; concrete htail_fiber OPEN)` |
| `CERT.3.2.7.C` | `[xW  B xA]` | 0.75 | `SignLogCapMomentClosing2752.closing_concrete` | `CERT.3.2.1` | `astra-w20` | `0b99463a8d` | — | opus-e1 (SOUND) | `hclosing closing-transition bound (SignLogCapMomentClosing2752.closing_concrete; content SOUND by neon-3, opus-e1, astra-w17, astra-w22, carbon-3; build fix by astra-w20 @ 0b99463a8d on bundle-0101e)` |
| `CERT.3.2.7.K` | `[xW  B xA]` | 0.75 | `SignLogCapMomentKey2752.hkey` | `CERT.3.2.1` | `opus-d1` | `b8c7e4d29b` | — | astra-w19 (SOUND) | `hkey key-conditioning bound (paper SignLogCapMomentKey2752.md, g6r7; AssemblyInterfaces2752.md: CERT.3.2.7 tail FITS & K FITS; Lean by opus-d1 @ b8c7e4d29b; audited SOUND by astra-w19 & astra-w20)` |
| `CERT.3.2.7.U` | `[xW  B  A]` | 0.75 | `SignLogCapMomentUnread2752.hunread` | `CERT.3.2.1` | `opus-d1` | `b8c7e4d29b` | — | — | `hunread unread-query bound restricted to live-witness classes (SignLogScanUnread2752.md; AssemblyInterfaces2752.md: FITS-WITH; Lean by opus-d1 @ b8c7e4d29b; conditional SOUND by astra-w19 & bramcohen-w8, two image gaps open and live-prefix Lean in progress)` |
| `CERT.3.2.T` | `[xW  B xA]` | 1.00 | `SignLogCapMomentTrace2752.concrete_signing_trace_partition` | — | `opus-d1` | `400e72a1e8` | — | opus-e1 (SOUND) | `Concrete signing trace partition lemma feeding hdom (census 7.8.3.5; opus-d1-moment-tail @ 400e72a1e8, trace data de2d11ae25, no premises)` |
| `CERT.3.2.8` | `[xW  B xA]` | 1.00 | `SignLogCapMomentSetup2752.dominates_7_8_3_5` | — | `opus-d1` | `400e72a1e8` | — | opus-e1 (SOUND) | `7.8.3.5 dominates (hdom): holds with equality by construction on opus-d1-moment-tail @ 400e72a1e8 (no premises; closing transition price moves to 3.2.2-3.2.7)` |
| `CERT.3.2.9` | `[xW  B xA]` | 1.00 | `SignLogCapMomentLift2752.sign_price_le_2_16` | `CERT.3.2.1` | `neon-1` | `2b597bf710` | — | astra-w19 (SOUND) | `Generic bridge: AverageSign (fun m => s.run .sign (sk,m)) -> (𝔼 m, s.signPrice sk m) ≤ (2 : ℝ)^16 (2b597bf710)` |
| `CERT.3.2.ASM` | `[xW  B xA]` | 0.75 | `SignLogCapMomentLift2752.sign_price_of_msg_traces` | `CERT.3.1.2`, `CERT.8.2.1`, `CERT.3.2.1`, `CERT.3.2.2`, `CERT.3.2.3`, `CERT.3.2.4`, `CERT.3.2.5`, `CERT.3.2.6.0`, `CERT.3.2.7.0`, `CERT.3.2.T`, `CERT.3.2.8`, `CERT.3.2.9` | `neon-1` | `2b597bf710` | — | astra-w19 (SOUND) | `Conditional moment assembly: StageLaws/Replay/OwnerCost/SetupTrace + keygen path/moment -> (𝔼 m, signer.signPrice sk m) ≤ (2 : ℝ)^16 (2b597bf710)` |
| `CERT.3.ASM` | `[xW  B xA]` | 0.25 | `SignAdaptiveMoment2752.images2752_compressionBudgets` | `CERT.3.2.ASM` | `neon-3` | `a9dfa5ee12` | — | opus-e1 (SOUND) | `CERT.3 assembly: Alias29.U2752.images2752.CompressionBudgets via images2752_compressionBudgets_iff (sole premise CERT.3.2.ASM; pending VM P-...23 cert3asm; SOUND: opus-e1, neon-2)` |
| `CERT.7.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752FinalAssembly2752.images2752_security_of_inputs` | `R.1`, `R.2`, `R.3`, `R.4`, `R.5`, `R.6`, `R.7`, `R.8`, `R.9`, `R.10`, `R.11`, `R.12.ASM`, `R.13.ASM`, `R.14.ASM`, `L.1.ASM`, `L.2.ASM`, `L.3.ASM`, `L.4.ASM`, `H.1.ASM`, `H.2.ASM`, `H.3.ASM`, `H.4.ASM`, `S.1`, `S.2`, `S.3` | `primary` | `8b0dacbaa7` | — | astra-w19 (SOUND) | `CERT.7 assembly: Alias29.U2752.images2752.Security from 22 inputs + int3 size-chain (R.7 caveat: preparedReader and physicalReader must be instantiated at constant rows Ut₀ hb C; SOUND: astra-w19, neon-2)` |
| `S.1` | `[xW  B xA]` | 0.50 | `Alias29CachedRows.readRows` | — | `neon-3` | `8b0dacbaa7` | — | astra-w19 (SOUND) | `∀ q : Query, known.read q = q.compute (cache semantic result; 8b0dacbaa7)` |
| `S.2` | `[xW  B xA]` | 0.50 | `Uniform2754ReplayVerified15.route15` | — | `neon-3` | `8b0dacbaa7` | — | opus-e1 (SOUND) | `Bundled replay conclusions route19/route16/route20/route15/route21 across Uniform2754ReplayVerified{15,16,19,20,21} (ReplayVerified17/18 absent at 8b0dacbaa7; SOUND: astra-w20, opus-e1)` |
| `S.3` | `[xW  B xA]` | 0.50 | `ShrinkTrim2752.chainZip` | — | `neon-3` | `78f735ed25` | — | astra-w19 (SOUND) | `∀ {zs ss}, passZip n w A T zs ss = true → Chain n w A T D zs (answerZip n w A T zs ss) (generic wrapper-fold semantics; trim-main @ 78f735ed25)` |
| `CERT.8.1` | `[xW  B xA]` | 0.25 | `Top2752KeygenTieFull.keygen_cycles_2752` | — | `astra-w22` | `2f776cb533` | — | neon-2 (SOUND) | `∀ h sk, (evalWithAnswerFn h (images2752.run .keygen sk)).cycles < CYCLE_LIMIT (fixed by astra-w22 @ 2f776cb533 on bundle-0101e; SOUND: neon-2)` |
| `CERT.8.2.1` | `[xW  B xA]` | 0.25 | `Top2752KeygenTieFull.keyEvidence` | — | `main` | `32321959e3` | — | bramcohen-w8 (SOUND) | `KeyEvidence images2752 Keygen.RootPackets.Pair (legacy pin 2a821cebe9 NOT SOUND at path_of_tie_at; corrected 32321959e3 SOURCE SOUND per bramcohen-w8 & neon-2; census 7.7.1)` |
| `CERT.8.2.2` | `[xW  B xA]` | 1.00 | `SignLogCapWalkOfferLeft2752.holds_initial` | — | `opus-b1` | `61ac1c934d` | — | neon-3 (SOUND) | `Owner walk potential (SignLogCapWalkPhi2752 + SignLogCapWalkOfferLeft2752; recorded name holds_spend_and_offer_budget absent, real decls in SignLogCapWalkOfferLeft2752; SOUND: neon-3, astra-w19; opus-b1-term77 @ 61ac1c934d)` |
| `CERT.8.2.3.1` | `[xW  B xA]` | 0.75 | `SignLogCapWalkAccount2752.owner_spine_and_point` | — | `opus-b1` | `61ac1c934d` | — | neon-3 (SOUND) | `OwnerAccount, OwnerControl, OwnerLengths, OwnerIdle, OwnerScanning, OwnerRest, OwnerStack, OwnerPoint + Usage sums (census 7.7.3.3.2.2; revised At takes ownerTop p at 61ac1c934d, pending VM term77)` |
| `CERT.8.2.3.2` | `[xW  B xA]` | 1.00 | `SignLogCapWalkLive2752.state_inv_and_frame_transport` | `CERT.8.2.3.1` | `opus-b1` | `3aaacffcc0` | — | neon-3 (SOUND) | `SignLogCapWalkUsage2752 + SignLogCapWalkLive2752: WalkCtx, TreeRegs, OfferRegs (W-1/W-2 fixed), RetainedState, PhysicalState, StateInv, usage sums (opus-b1 @ 3aaacffcc0; entry-fix e u for 0x18f8 in walk-main rebase)` |
| `CERT.8.2.3.3` | `[xW  B xA]` | 1.00 | `SignLogCapWalkRootSweep2752.root_sweep_preserves_state_inv` | `CERT.8.2.3.2` | `opus-b1` | `65082e51bb` | — | neon-3 (SOUND) | `Owner root 0x101040 instantiation of root_fresh_descend, child_return_fresh_scan, reload_resumed_with_step, pop/drained, orient, advance_half_step (opus-b1 @ 65082e51bb, built locally)` |
| `CERT.8.2.3.4` | `[xW  B  A]` | 0.75 | `SignLogCapWalkInit2752.live_at_initial_and_budget_hook` | `CERT.8.2.2`, `CERT.8.2.3.2` | `Codex Cedar` | `b3f589989ca68a78ae6d4afb5d27879095531070` | — | — | `For every Source and Start, LivePlus holds at the initial state and installed owner-walk budget, with LiveAt and its budget facts inside the witness (census 7.7.3.3.2.2; #558)` |
| `CERT.8.2.4.1` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgeSeekTip2752.edge_seek` | `CERT.8.2.2`, `CERT.8.2.3.2` | `neon-3` | `446e5739a3` | — | astra-w19 (SOUND) | `edge_seek (Codex Cedar SOUND) & edge_tip (astra-w19 SOUND as explicit local contract with tab/degree entry premises as named inputs @ 446e5739a3)` |
| `CERT.8.2.4.2` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgeScan2752.edge_nonrootScan_and_down` | `CERT.8.2.2`, `CERT.8.2.3.2` | `opus-b1` | `61ac1c934d` | — | neon-3 (SOUND) | `Cuts 3 & 4 (nonrootScan partner hit & exhaustion + nonrootDown) local Edge lemmas (census 7.7.3.3.2.3; opus-b1 @ 61ac1c934d, local rc 0, 6.8 GB peak)` |
| `CERT.8.2.4.3` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgePair2752.edge_pair_deep` | `CERT.8.2.2`, `CERT.8.2.3.2` | `neon-3` | `810c4da2c8` | — | Codex Cedar (SOUND) | `Cut 5 (nonrootMatch deep save 4 <= r < d.count) local Edge lemma (census 7.7.3.3.2.3; neon-3-walk-edges @ 810c4da2c8)` |
| `CERT.8.2.4.4` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgePair2752.edge_pair_indexed` | `CERT.8.2.2`, `CERT.8.2.3.2` | `neon-3` | `810c4da2c8` | — | Codex Cedar (SOUND) | `Cuts 6a & 6b (nonrootMatch indexed r in {2,3}, Accept and reject) local Edge lemmas (census 7.7.3.3.2.3; neon-3-walk-edges @ 810c4da2c8)` |
| `CERT.8.2.4.5` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgeRoot2752.edge_root_and_childBack` | `CERT.8.2.2`, `CERT.8.2.3.3` | `opus-b1` | `65082e51bb` | — | neon-3 (SOUND) | `Cuts 7a-7d (rootFresh, childBack root & deep, rootPending) local Edge lemmas (opus-b1 @ 65082e51bb, built locally)` |
| `CERT.8.2.4.6` | `[xW  B xA]` | 1.00 | `SignLogCapWalkEdgeOffer2752.edge_atOffer_paid_and_empty` | `CERT.8.2.2`, `CERT.8.2.3.3` | `neon-3` | `8fbeda04fb` | — | neon-2 (SOUND) | `Cuts 8a-8d & Cut 9 (atOffer paid_edge all 4 judge outcomes & empty_edge miss; includes Bundle H capwalk 8.1.2.1.1.8; neon-3 RL-01 pushed @ 8fbeda04fb for VM probe; RA-41 SOUND: neon-2) (census 7.7.3.3.2.3; #558)` |
| `CERT.8.2.ASM` | `[xW  B  A]` | 0.50 | `Uniform2752CertificateOwnerWalk.installed_owner_walk` | `CERT.8.2.1`, `CERT.8.2.3.4`, `CERT.8.2.4.1`, `CERT.8.2.4.2`, `CERT.8.2.4.3`, `CERT.8.2.4.4`, `CERT.8.2.4.5`, `CERT.8.2.4.6` | `Codex Cedar` | `b3f589989ca68a78ae6d4afb5d27879095531070` | — | — | `For every hash and signing input, the installed initial state and all owner edges supply Reserve.WalkAtTop (census 7.7.3.3.2; #558)` |
| `CERT.8.3` | `[xW  B xA]` | 0.25 | `VerifierLimits2752.limits_proved` | — | `main` | `392d492523` | — | bramcohen-w8 (SOUND) | `∀ h x, (evalWithAnswerFn h (images2752.run .verify x)).cycles < CYCLE_LIMIT (via VerifierLimits2752.limits_proved; SOUND: bramcohen-w8, astra-w17, astra-w22, neon-1, astra-w20)` |
| `CERT.8.ASM` | `[xW  B xA]` | 0.25 | `SignLogCapTotalTermination2752.termination_of_walk` | `CERT.8.1`, `CERT.8.2.1`, `CERT.8.2.ASM`, `CERT.8.3` | `opus-b1` | `49d6ba9366` | — | neon-3 (SOUND) | `CERT.8 assembly: Alias29.U2752.images2752.Termination via termination_of_walk (AssemblyInterfaces2752.md: FITS-WITH; conditional assembler; SOUND: neon-3; conditional SOUND: neon-1, astra-w20 reserve total 2^36 - 1)` |
| `R.1` | `[xW  B xA]` | 0.50 | `SignLogInstalledGridScope2752.scope_log` | — | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `logDomain a ⊆ PopulationScope.domain a Q (census 1.1.1.3)` |
| `R.2` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_ft` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk t x, UpperFacts (Ut₀ (paidFocusedCalls hb) ρ sk) t x 3 (census 1.1.1.5)` |
| `R.3` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_fs` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk s x, UpperFacts (Us₀ (paidFocusedCalls hb) ρ sk) s x 2 (census 1.1.1.6)` |
| `R.4` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_fb` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk b x, UpperFacts (Ub₀ (paidFocusedCalls hb) ρ sk) b x 1 (census 1.1.1.7)` |
| `R.5` | `[xW  B xA]` | 0.50 | `ReaderPaidCylinder2752.reader_fo` | — | `neon-2` | `e39f851a2b` | — | opus-b1 (SOUND) | `∀ ρ sk p x, OwnerFacts (Uo₀ (paidFocusedCalls hb) ρ sk) p x (census 1.1.1.8)` |
| `R.6` | `[xW  B xA]` | 0.50 | `Uniform2752ReaderInputs2752.reader_rows` | — | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `RowsPremise D (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.9)` |
| `R.7` | `[xW  B xA]` | 1.00 | `Uniform2752ReaderLogRecord.reader_factors` | — | `neon-1` | `d762d933c8` | — | opus-e1 (SOUND) | `RowFactors (D := D) κ (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) (census 1.1.1.10; pending VM P-...23-primary-r7)` |
| `R.8` | `[xW  B xA]` | 0.50 | `ReaderForwardLeaves2752.tagInputs2752` | `R.13.2.2` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `TagInputs.T (tagInputs2752 D Ut Us Ub Uo hb C sel) : Tags (RawTable × Experiment.Seed D) Z (concrete sel requires R.13.2.2; census 1.1.1.11a; SOUND: astra-w19, neon-3)` |
| `R.9` | `[xW  B xA]` | 0.50 | `Uniform2752ReaderPartialAssembly2752.TagInputs.rep_tags` | `R.8` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `g.T.Represents (avgKeys nu (Experiment.original D)) for g := tagInputs2752 ... sel (census 1.1.1.11b)` |
| `R.10` | `[xW  B xA]` | 0.50 | `Uniform2752ReaderPartialAssembly2752.TagInputs.hu` | `R.8` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `∀ k, g.T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) (census 1.1.1.11c)` |
| `R.11` | `[xW  B xA]` | 0.50 | `Uniform2752ReaderPartialAssembly2752.TagInputs.full` | `R.8` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → 0 < g.T.mass k → g.T.live k (census 1.1.1.11d)` |
| `R.12.1` | `[ W  B  A]` | 0.75 | `ReaderTagLeafProjection2752.key_tree_opening_id` | `R.8`, `R.13.2.2` | `astra-w22` | — | — | — | `Visible-history condition 1: key/tree/opening identification (paper route ReaderStartRepair2752.md & ReaderPosteriorLookup2752.md: paidBase + posteriorData + freshAtMember hold on paper)` |
| `R.12.2` | `[ W  B  A]` | 0.75 | `ReaderTagLeafProjection2752.pw_consistency` | `R.12.1` | `astra-w22` | — | — | — | `Visible-history condition 2: P/W consistency for installed source & TagLeafProjection (g6r7 math, astra-w22 Lean)` |
| `R.12.3` | `[ W  B  A]` | 0.75 | `ReaderTagLeafProjection2752.action_feasibility` | `R.12.1` | `astra-w22` | — | — | — | `Visible-history condition 3: action feasibility for installed source & TagLeafProjection (g6r7 math, astra-w22 Lean)` |
| `R.12.4` | `[ W  B  A]` | 0.75 | `ReaderTagLeafProjection2752.balance_condition` | `R.12.2`, `R.12.3` | `astra-w22` | — | — | — | `Visible-history condition 4: balance condition for installed source & TagLeafProjection (g6r7 math, astra-w22 Lean)` |
| `R.12.5` | `[ W  B  A]` | 0.75 | `ReaderTagLeafProjection2752.mark_coverage` | `R.12.1` | `astra-w22` | — | — | — | `Visible-history condition 5: mark coverage for installed source & TagLeafProjection (g6r7 math, astra-w22 Lean)` |
| `R.12.ASM` | `[ W  B  A]` | 0.50 | `ReaderTagLeafProjection2752.installed_source_and_projection` | `R.8`, `R.13.2.2`, `R.12.1`, `R.12.2`, `R.12.3`, `R.12.4`, `R.12.5` | `astra-w22` | — | — | — | `R.12 assembly: construct installed source and TagLeafProjection together before S satisfying visible-history conditions (replaces vacuous defaultTagLeafProjection; g6r7 math, astra-w22 Lean; pending paidBase interface update d483a0a17f / 17b738a508 held on g6r7 audit + VM build)` |
| `R.13.1` | `[xW  B xA]` | 0.50 | `ReaderConcretePopulation2752.ConcretePopulationSpec.count` | `R.9`, `R.13.2.2` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `(Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) = lostMass F T * Fintype.card (S.P.space (Q - 6)) (census 1.1.1.13.1)` |
| `R.13.2.1` | `[xW  B xA]` | 0.75 | `ReaderConcreteKernel2752.DecodedKernel.fiberEquiv` | — | `astra-w21` | `6d3d379e0c` | — | astra-w19 (SOUND) | `Generic kernel infrastructure: prodDraw, liftedPerm2752, idle_of_perm, rowCount_card_of_perm, and DecodedKernel.fiberEquiv (K0-K2; 6d3d379e0c)` |
| `R.13.2.2` | `[ W  B  A]` | 1.00 | `ReaderConcreteKernel2752.posterior_kernel_same_and_rows` | `R.13.2.1` | `astra-w21` | — | — | — | `Concrete posterior kernel K, Φ_S same' / per-base count equality same (Eqs. 1-2, also feeding transportedTuple_eq), tagRow_fresh, and obsHead_fresh (ReaderKernelAudit2752.md: posterior norm, joint marginal, same & row count SOUND; §5.4 literal application NOT SOUND; Lean owner: astra-w21)` |
| `R.13.3` | `[xW  B xA]` | 1.00 | `ReaderInstalledSuffixBill2752.remainingReaderHypotheses_of_spec` | `R.12.ASM`, `R.13.2.2`, `R.13.5.1` | `neon-3` | `0f43ad445d` | — | astra-w20 (SOUND) | `Conditional reducer from ConcreteDirectSpec (SOUND as conditional reducer per astra-w20 & carbon-1 @ f84eea07bd; AssemblyInterfaces2752.md: FITS-WITH for h_excl; paidBase + winnerEvidence migration pushed by neon-2 @ 36b516c7e1; carbon-2 Stage-3 closure @ 9b898f0a72 29,502 checks PASS; carbon-3 RL-22 paper repair + replay PASS @ f6d3747381 for 4 suffix obligations)` |
| `R.13.4.1` | `[xW  B xA]` | 0.50 | `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued` | `R.13.2.2`, `R.13.4.3`, `R.14.2` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `Conditional bridge: IssuedEvidence + placement equalities -> exact BoundsOpenHypotheses.agreeStep via SignedRow.grid, scopeWalk, and Match.issue_advance (D1/D3/D4; 6d3d379e0c)` |
| `R.13.4.2` | `[xW  B xA]` | 0.75 | `ReaderMaskAccepted2752.maskExcludes_of_stageFailure` | `R.13.2.2`, `R.14.2` | `neon-3` | `0f43ad445d` | — | bramcohen-w8 (SOUND) | `OpeningWinner.MaskExcludes from stage failure + place_eq_picked + hlive_of_kept (SOUND conditional per bramcohen-w8; spec.h_act_sub & spec.h_excl still open; 0f43ad445d)` |
| `R.13.4.3` | `[xW  B xA]` | 1.00 | `Uniform2752NonceProducedAgreement2752.issuedEvidence_of_direct` | `R.13.4.2`, `R.13.4.4` | `neon-3` | `0f43ad445d` | — | bramcohen-w8 (SOUND) | `Conditional reducer to IssuedEvidence (directRows d hb) Q sites back inside (SOUND conditional per bramcohen-w8; ConcreteDirectSpec.h_prod still open; 0f43ad445d; auxiliaries 17882727c0 audited by astra-w22 @ d64e6880ea)` |
| `R.13.4.4` | `[xW  B xA]` | 1.00 | `Uniform2752NonceWinnerEvidence.winnerEvidence` | `R.13.4.2` | `astra-w23` | `d288a6bc05` | — | bramcohen-w8 (SOUND) | `IssuedEvidence for paidOrderedRows (reachedReplay_offer / winnerEvidence; astra-w23 @ d288a6bc05 + winnerAgreement; SOUND conditional: bramcohen-w8, SOUND: neon-3; MarkedPair.lean:62,66 resolved, 79/79 modules)` |
| `R.13.5.1` | `[xW  B xA]` | 1.00 | `ReaderInstalledWalkGates2752.concrete_gd_walk_and_gates` | `R.13.4.1`, `R.13.4.3`, `R.14.2` | `neon-3` | `11a7f3a761` | — | opus-g1 (SOUND) | `Construct concrete GD : GridData, Tf, hΔ, hgate; lift Trial.{x1, hX, fits, hIL} and release_pair (so, signal) across OnDraw + scopeWalk (carbon-2 paper §3 mod 3, 4.5.6; ReaderInstalledWalkGates2752 & named lemmas SOUND)` |
| `R.13.5.2` | `[xW  B xA]` | 1.00 | `ReaderInstalledLiveFees2752.installed_budget` | `R.13.5.1` | `neon-3` | `0f43ad445d` | — | bramcohen-w8 (SOUND) | `r6Kind/r6Row + installed_budget (SOUND: bramcohen-w8; eD/eM/eA still assume ConcreteDirectSpec.famD/famM/famA; 0f43ad445d)` |
| `R.13.6.1` | `[ W  B  A]` | 1.00 | `ReaderRowCharges2752.hit_dq_mid_up_j_bounds` | `R.13.5.2`, `R.14.2` | `astra-w22` | — | — | — | `HitDQ, HitMid, HitUp, and J bounds (hD0, hM, hA, hJ) on concrete GD (census 4.7)` |
| `R.13.6.2` | `[ W  B  A]` | 1.00 | `ReaderRowCharges2752.mass_transfer_and_pointwise_budget` | `R.13.6.1` | `astra-w22` | — | — | — | `Mass transfer (eD, eM, eA, 9.5) and pointwise row budget <= fee (census 1.1.1.13.7; includes Bundle H reader rows)` |
| `R.13.7` | `[ W  B  A]` | 0.75 | `Uniform2752NonceInstalledPopulation2752.grid_population_residuals` | `R.13.1`, `R.13.4.3`, `R.13.6.2`, `R.14.2` | `astra-w23` | — | — | — | `Population bounds hI_pop, per-ω hKb (drawCharge_at), and hL_pop (hL_pop_of_preExchange) on shared S.back and S.readout (census 1.1.1.13.5, 5.1; ReaderRemainingAudit2752.md C3 per-exterior charge SOUND; policyDraw sub-piece audited SOUND by bramcohen-w8 @ 1fbd8afc18 / 8dd9e3b6b7)` |
| `R.13.8.1` | `[ W  B  A]` | 1.00 | `ReaderPopulation2752.gridBounds_of_place_pop` | — | `opus-g1` | — | — | — | `Bundle E (a): integrate astra-w21-measure into astra-w23-issued-roots closing ReaderPopulation2752.gridBounds_of_place_pop (merge 933f9ac3a in ancestry; no closed assembly yet; 118 conflicted files on main)` |
| `R.13.8.2` | `[xW  B xA]` | 1.00 | `ReaderReceiptOrders2752.Receipt.At.orders` | `R.13.8.1` | `opus-g1` | `e6291aba1d` | — | astra-w19 (SOUND) | `Bundle E (b): Receipt.At.orders (a : l.At s w m q z) (b : r.At s v n q y) -> PaidOrder l.x ∧ PaidOrder r.x ∧ l.Shared r ∧ l.x.rowIndex = r.x.rowIndex (e6291aba1d)` |
| `R.9.3.A` | `[xW  B xA]` | 0.50 | `Uniform2752NonceMemberCarry.paidCells_offer` | `R.13.8.1` | `opus-g1` | `151bd55282` | — | opus-e1 (SOUND) | `Bundle E (9.3): offerCarry core (paidCells_offer, menu-independent and satisfiable; opus-g1 replay9 @ 151bd55282, needs VM build)` |
| `R.9.3.B` | `[xW  B xA]` | 0.50 | `Uniform2752NoncePaidInactive.offered_to_eligiblePaid` | `R.9.3.A` | `opus-g1` | `d288a6bc05` | — | opus-e1 (SOUND) | `Bundle E (9.3): Offered -> EligiblePaid (Theorem 8.4; opus-e1 SOUND on replay9 @ 151bd55282; actual decl in Uniform2752NoncePaidInactive @ d288a6bc05 per carbon-1 2523ac9cce & carbon-3 f727e65890)` |
| `R.9.3.C` | `[xW  B xA]` | 0.75 | `Uniform2752NoncePaidInactive.paidInactiveSuccess` | `R.9.3.A`, `R.9.3.B`, `R.5.4.3.3.7` | `astra-w23` | `d288a6bc05` | — | bramcohen-w8 (SOUND) | `Bundle E (9.3): PaidInactiveSuccess for offerCarry start (astra-w23-normalized @ d288a6bc05; consumes census 5.4.3.3.7; SOUND: bramcohen-w8, neon-3, carbon-1 @ 2523ac9cce)` |
| `R.5.4.3.3.7` | `[xW  B xA]` | 1.00 | `Uniform2752NonceNormalizedStart.deterministic_normalized_observation` | `R.13.8.1` | `astra-w23` | `d288a6bc05` | — | bramcohen-w8 (SOUND) | `Build the deterministic normalized observation before installation (census 5.4.3.3.7; astra-w23-normalized @ d288a6bc05; SOUND: bramcohen-w8, neon-3)` |
| `R.13.8.5` | `[xW  B xA]` | 0.75 | `ReaderSelectedReplay2752.selectedReplay` | `R.13.8.1` | `opus-g1` | `8090c78102` | — | neon-3 (SOUND) | `Bundle E (9.4.2): ReaderSelectedReplay2752.selectedReplay (SOUND: neon-3 at 8090c78102; resultAcross still open)` |
| `R.13.8.6` | `[xW  B xA]` | 1.00 | `Uniform2752NonceBuilderAcross.builderAcross` | `R.13.8.1` | `opus-g1` | `e6291aba1d` | — | astra-w19 (SOUND) | `Bundle E (f): 9.2.1 builderAcross conditional contract (opus-g1-replay9 @ e6291aba1d)` |
| `R.13.8.7` | `[xW  B xA]` | 1.00 | `ReaderRowGate2752.row_families` | `R.13.8.1` | `opus-g1` | `e6291aba1d` | — | bramcohen-w8 (SOUND) | `Bundle E (g): 9.1.3 ReaderRowGate2752.{row_families, row_columns, usable_columns} (e6291aba1d; SOUND: bramcohen-w8, neon-3; recordAt_eq_deep_record absent)` |
| `R.13.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752ReaderInputs2752.boundsOpenOfInputs` | `R.13.1`, `R.13.2.2`, `R.13.3`, `R.13.4.1`, `R.13.4.3`, `R.13.5.1`, `R.13.5.2`, `R.13.6.2`, `R.13.7`, `R.13.8.2`, `R.9.3.B`, `R.9.3.C`, `R.13.8.5`, `R.13.8.6`, `R.13.8.7` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `R.13 assembly: (boundsOpenOfInputs h b₀).bounds : GridBounds ... (via ReaderPopulation2752.gridBounds_of_place_pop; conditional assembly)` |
| `R.14.1` | `[ W  B  A]` | 1.00 | `ReaderMenuMaskStable2752.concrete_columnLaw` | `R.13.2.2` | `astra-w21` | — | — | — | `7-layer liveCount stability on DirectData/directRows feeding columnLaw_of_fiber_shift (K3; carbon-3 Sec 7.2-7.3 @ 7b4577402f, bramcohen-w8 conditional SOUND; overlay chain 15 theorems SOUND by bramcohen-w8 @ 628abea309; NonceDirectLaw2752 6/6 @ 4b6f895be6, NonceSlotMarginal2752 5/5 @ eba7f7a82f, NonceGenuineSwap2752 6/6 @ a7b39064d1 SOUND by carbon-3)` |
| `R.14.2` | `[xW  B xA]` | 0.50 | `ReaderConcretePopulation2752.ConcretePopulationSpec.back_phys_and_readout` | `R.9`, `R.13.2.2`, `R.14.1` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `SignedRow.Room via liftedRoom_of_columnLaw and unified S.back giving BOTH Physical and PoolReadout (K3-K4, D5)` |
| `R.14.ASM` | `[xW  B xA]` | 0.50 | `ReaderConcretePopulation2752.ConcretePopulationSpec.transfer` | `R.1`, `R.9`, `R.14.1`, `R.14.2`, `CERT.2.ASM` | `neon-2` | `6d3d379e0c` | — | astra-w19 (SOUND) | `R.14 assembly: logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q))` |
| `L.1.1` | `[xW  B xA]` | 1.00 | `SourceLowLoad06_2752.finalRow_loads_00_09` | — | `neon-1` | `e731462158` | — | opus-e1 (SOUND) | `∀ t : Fin 28, t.val < 10 → finalRow t = true (per-load SourceLowLoad00_04 + T05..T09; pending VM P-...23-primary-lowloads)` |
| `L.1.2` | `[xW  B xA]` | 1.00 | `SourceLowLoad10_2752.finalRow_loads_10_19` | — | `neon-1` | `e731462158` | — | opus-e1 (SOUND) | `∀ t : Fin 28, 10 ≤ t.val ∧ t.val < 20 → finalRow t = true (per-load SourceLowLoadT10..T19; pending VM P-...23-primary-lowloads)` |
| `L.1.3` | `[xW  B xA]` | 1.00 | `SourceLowLoad20_2752.finalRow_loads_20_27` | — | `neon-1` | `e731462158` | — | opus-e1 (SOUND) | `∀ t : Fin 28, 20 ≤ t.val → finalRow t = true (per-load SourceLowLoadT20..T27; pending VM P-...23-primary-lowloads)` |
| `L.1.4` | `[xW  B xA]` | 0.25 | `SourceLowBridge2752.finalCertificate_of_rows` | `L.1.1`, `L.1.2`, `L.1.3` | `neon-2` | `4a495fcaa1` | — | astra-w19 (SOUND) | `finalCertificate = true from per-load finalRow t = true for all t : Fin 28` |
| `L.1.ASM` | `[xW  B xA]` | 0.25 | `SourceLowBridge2752.low_rows_of_final` | `L.1.4` | `neon-2` | `4a495fcaa1` | — | astra-w19 (SOUND) | `L.1 assembly: CommonPairRows from finalCertificate = true (census 6.1.1)` |
| `L.2.ASM` | `[xW  B xA]` | 0.25 | `SourceLowBridge2752.low_terminal_of_final` | `L.1.4` | `neon-2` | `4a495fcaa1` | — | astra-w19 (SOUND) | `L.2 assembly: dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 from finalCertificate = true (census 6.1.2-6.1.4)` |
| `L.3.1` | `[xW  B xA]` | 0.75 | `Uniform2752InteriorQuotedAssembly.QuotedSpec.toSlices` | — | `neon-2` | `7b82f55c1e` | — | neon-3 (SOUND) | `QuotedSpec.toSlices conditional reducer (nonempty case consumes qs.fiber; does not yet close SourceCheck.slices across 75 pairs; 7b82f55c1e; SOUND: neon-3)` |
| `L.3.2` | `[xW  B  A]` | 1.00 | `Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers` | `L.3.3.4` | `carbon-2` | `6d36b31dc2` | — | — | `SourceCheck.first/other PhysicalDate and M13-M16 canonical jointLedgers closure (census 6.2.2.6, 6.2.2.12-13; carbon-2-joint-glue @ 6d36b31dc2 fixes bookOf block 8-10 rep to 8 & #588/#589; carbon-2-m13-handoff @ 9796c15b63 verified 65,270 tailExact + 27,394 Core.cell checks PASS, 0 Lean modules used old prose shortcuts)` |
| `L.3.3.1` | `[xW  B xA]` | 1.00 | `Uniform2752InteriorJointConcreteLayout.smallEncoding` | — | `opus-b1` | `bd3ad22891` | — | astra-w19 (SOUND) | `firstRank + smallEncoding : Small.Encoding (Idx G) largePool 28 (opus-b1-joint-staged @ bd3ad22891)` |
| `L.3.3.2` | `[xW  B xA]` | 1.00 | `Uniform2752InteriorJointHRefLevels.hrefPrices_bill_le` | `L.3.3.1` | `opus-b1` | `bd3ad22891` | — | astra-w19 (SOUND) | `For q ≤ 28, column bill over i ≤ q bounded by HRef via small, levels, mxOf, and hrefPrices_pay (opus-b1-joint-staged @ bd3ad22891)` |
| `L.3.3.3` | `[xW  B xA]` | 0.75 | `Uniform2752InteriorBandGridBill.Catalog.grid_bill` | `L.3.3.1` | `opus-b1` | `bd3ad22891` | — | astra-w19 (SOUND) | `Catalog.grid_bill conditional transfer from model hypotheses to grid bill (opus-b1-joint-staged @ bd3ad22891)` |
| `L.3.3.4` | `[xW  B xA]` | 1.00 | `Uniform2752InteriorJointNontripleCatalog.firstNontriple` | `L.3.3.2`, `L.3.3.3` | `opus-b1` | `bd3ad22891` | — | astra-w19 (SOUND) | `firstNontriple conditional architecture applying L.3.3.2 & L.3.3.3 (explicit hEnc/hHyp/hSupp/hNear/hLive/hG/hK/hDen/hRoom hypotheses; bd3ad22891)` |
| `L.3.4.0` | `[xW  B xA]` | 0.50 | `Uniform2752InteriorPairBridge2752.exactSum_le_of_pairBound` | `L.3.2` | `neon-1` | `b85406219b` | — | astra-w19 (SOUND) | `Symbolic bridge: cs75_sum = 2220768243, fastJointKernel_eq, pairBound_of_nat, and exactSum_le_of_pairBound (census 6.2.3.1; b85406219b)` |
| `L.3.4.1` | `[xW  B xA]` | 1.00 | `Uniform2752InteriorPairAll75.pairBound_all_75` | `L.3.1`, `L.3.4.0` | `astra-w22` | `5667f2d751` | — | neon-2 (SOUND) | `Generated 75-pair PairBound fastJointKernel cs75 certificates across all 75 priced pairs (census 6.2.3; carbon-2 @ eab7d5201f & bbdff270ee verified 75/75 PASS with bookOf=8, sum_ceil=2,209,045,034 <= 2,220,768,243, 9,704/9,704 roundedValue; wired via fast_pairBound_all_75 & exactSum_fastJointKernel_price on 5667f2d751)` |
| `L.3.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752CertificateJoint.interior_joint_bound` | `L.3.1`, `L.3.2`, `L.3.3.4`, `L.3.4.0`, `L.3.4.1` | `carbon-2` | `5667f2d751` | — | neon-2 (SOUND) | `L.3 assembly: 2^20 * Physical.totalCost Physical.exactRows ≤ 2530580843 (census 6.2; carbon-2 RL-23 @ 5667f2d751 wires certificate_pairs, buildTailIn_tailExact, livePair, liveJoint, interior_joint_bound* & images2752_certificate_with_walk_*; 1st audit neon-2 RA-45 SOUND)` |
| `L.4.1` | `[xW  B  A]` | 0.75 | `FastEndDP2752.dpFull_eq` | — | `neon-3` | `115270e05d` | — | — | `dpSecond_eq & dpFull_eq over FastEndBook2752 (sparse9 speedup pushed at neon-2-fastend-sparse9 @ 115270e05d, fast-deps probe queued)` |
| `L.4.2` | `[xW  B xA]` | 0.75 | `Uniform2753Sides.Sides.cost_eq` | — | `neon-2` | `0f2ed543ee` | — | astra-w19 (SOUND) | `∀ g ∈ Icc 1 28, cost g = (costNum g : ℚ) / 2^(2*K) via flat-array SidesFastDP{,1,2} (0f2ed543ee)` |
| `L.4.3` | `[xW  B xA]` | 0.75 | `Uniform2752LateDirectLow6.Low.low_6` | `L.4.5` | `neon-2` | `0f2ed543ee` | — | neon-3 (SOUND) | `Low.low_345 & Low.low_6 direct bounds by Six.ticks (plus OpenWeightedFastDP.endCost; 0f2ed543ee; SOUND: neon-3)` |
| `L.4.4` | `[xW  B xA]` | 0.75 | `Uniform2752LateWeightedRankTables.checked0` | — | `neon-2` | `0f2ed543ee` | — | neon-3 (SOUND) | `checked0/1/2/8 : checkTable i tablei = true (plus LateExactPrefixAll; 0f2ed543ee; SOUND: neon-3)` |
| `L.4.5` | `[xW  B xA]` | 0.50 | `Uniform2752NativeChart41Fast.audit41` | `L.4.1` | `neon-2` | `0f2ed543ee` | — | neon-3 (SOUND) | `NativeChart41Fast.audit41 (Audited 40 chart41) + LateProfilesFastDP.shapeBound (0f2ed543ee; SOUND: neon-3)` |
| `L.4.6` | `[xW  B  A]` | 1.00 | `Uniform2752LateProductFastDP.weightedIncompleteFastDP` | — | `neon-2` | `0f2ed543ee` | — | — | `pooled incomplete ≤ 384789314 via rootBound_of_checkAllTriples132 + fastDP_132_ok (neon-3 latefast-c43 fix @ b12e999b10)` |
| `L.4.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752LatePort.lateSum2752` | `L.4.1`, `L.4.2`, `L.4.3`, `L.4.4`, `L.4.5`, `L.4.6` | `neon-2` | `0f2ed543ee` | — | astra-w19 (SOUND) | `L.4 assembly: Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144 (census 6.3 / 6.3.2; 0f2ed543ee)` |
| `H.1.1` | `[xW  B xA]` | 1.00 | `Uniform2752SweepDirected.sweep_of_directed_check` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `LawBox + 2^200 pure-Nat directed 8-bracket checker over SweepDirected{16,32,64} for all 78 rows (neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.1.2` | `[xW  B xA]` | 0.75 | `Uniform2752SweepTransferGraph.sweep_ready_and_transfer_graph` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `Compressed Sweep{16,32,64}Ready2752, SweepWaveBooks, and computed SweepTransferGraph DAG (neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.1.ASM` | `[xW  B xA]` | 0.75 | `Uniform2752HeavyInputs2752.heavyInputs_closed` | `H.1.1`, `H.1.2` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.1 assembly: heavyInputs_closed.sweepRetained (Uniform2752SweepRetained.sweepRetained_of_caps + SweepDonor.sweepCapAll_closed) matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; SOUND: opus-e1, carbon-3 RA-24 @ f8381f5733; pending VM heavy)` |
| `H.2.1` | `[xW  B xA]` | 1.00 | `Uniform2752S1bCheckFast.CheckLoadFast.tables_of_load` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `Factored 17 S1bLoad29..45 slabs (51 cells) + ImageStreamCodec2752 compressed S1bLoad*Data (neon-1-heavy-bytes @ 959493032a; SOUND: opus-e1, carbon-3 RA-24 @ f8381f5733; pending VM heavy)` |
| `H.2.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752S1bAll.firstRetained_closed` | `H.2.1` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.2 assembly: heavyInputs_closed.firstRetained matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.3.ASM` | `[xW  B xA]` | 0.50 | `Uniform2752S1bAll.middleRetained_closed` | `H.2.1` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.3 assembly: heavyInputs_closed.middleRetained matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.4.1` | `[xW  B xA]` | 0.75 | `HeavyFinalSlabs0.final_slabs_0_1_2` | — | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `HeavyFinalSlabs{0,1,2} closing 36 ≤ j < 44 for all i+1 < 46 (neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
| `H.4.ASM` | `[xW  B xA]` | 0.50 | `HeavyFinalDate2752.finalDate_closed` | `H.4.1` | `neon-1` | `959493032a` | — | opus-e1 (SOUND) | `H.4 assembly: heavyInputs_closed.finalDate matching FinalAssembly.HeavyInputs (0 open premises; neon-1-heavy-bytes @ 959493032a; pending VM heavy)` |
