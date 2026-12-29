# Written coverage of `images2752.Security` at 2,752

Snapshot: `origin/main` at `8acfc7a880`, plus every unmerged branch on
`origin` (2,306 refs, read 29 December). This map starts from
`Alias29.U2752.images2752_security`
([SecurityClose2752](../../src/SecurityClose2752.lean)) and follows each
named hypothesis and input structure down to its leaves. It is a map of
what is **written**, not a referee report. Each leaf has one status:

* **(a)** proved on main, with no remaining hypothesis;
* **(b)** Lean written on a branch (branch and sha, plus the build record
  from the shared queue where one exists);
* **(c)** math written only (the note is cited);
* **(d)** not written.

Rows follow the IDs of [LeanRemaining2752](LeanRemaining2752.md) and
[TopInputs2752](TopInputs2752.md). "Queue" means the shared build queue:
PASS jobs are named by job id. "No job" means no queue job built that sha
with a probe on the cited module.

## Counts

| Status | Leaves |
|---|---|
| (a) proved on main | 8 |
| (b) Lean on a branch | 6 |
| (c) math only | 19 |
| (d) not written | 0 |
| **total** | **33** |

Every leaf has at least a written argument. Eight are closed on main.
The six (b) leaves are all reductions to further named inputs, not
closures. The (c) leaves are spread over every branch of the tree:
retain, interior, heavy bill, reader and completeness.

## Two findings first

1. **Which signer.** On main, `images2752` is
   `submission Keygen.Image2752.image Signer.image Verifier.image`
   ([Images2752](../../src/Images2752.lean)). Since the 29 December switch to
   option (b), the signing work is stated for the failure-log signer
   `SignerLog.image`. Its completeness wrappers live on branches:
   `SignLogComplete2752` and `SignLogIssuance2752` on
   `bramcohen/carbon-a1-caporders`, and the `SecurityClose2752` wrappers
   on `sub` in `SignLogClose2752` on `bramcohen/opus-c1-signlog-close2`
   (`c6c04de484`). The leaves below that depend on the signer (S11, A5,
   and through C also R8) are covered only for `SignerLog`. As stated on
   main, the goal `images2752.Security` names the old signer. The
   milestone should name `sub` or redefine `images2752`, and this map
   should then be re-pointed at that top.
2. **`images2752_low_bill_of_ticks` is off-route.** It asks for retain
   ≤ 1023.28 + 0.123 and joint ≤ 2224520771 / 2²⁰. Every written retain
   bound is larger: 1136 on the grouped route below (1016.573717 direct +
   117.578906 terminal ≤ 1136). The interior route proves joint ≤ 4271/2,
   not the tick figure. Use the generic `images2752_low_bill` with
   F = 1136, J = 4271/2 and L = 1144. Its arithmetic side conditions
   (F ≤ 1432, J ≤ 4271/2, L ≤ 1144) hold by `norm_num`.

## The joins

The joins are counted in no row. Each one turns its children into its
parent.

| Join | Where | Status | Leaves left |
|---|---|---|---|
| `images2752_security` (R, hM1, hH1, hkg) | main, SecurityClose2752 | proved | R, hM1, hH1 (hkg is a leaf, closed) |
| `Narrow.security_images2752_rankStep` + rank instance | main, Uniform2752FinalPProductRootCostV5N | proved | as above |
| `images2752_low_bill` (hM1 from retain, joint, late) | main, SecurityClose2752 | proved | retain, joint |
| `retainOfCommon` (retain ≤ 1136.123 from `CommonPairRows` and terminal) | `opus-f1-common` `ed99052cad`, Uniform2752RetainAssembly (queue PASS `20261229T123139-bramcohen-w8-assembly1` at `2857140cf5`) | branch | Z, W3 |
| `InteriorFold.joint_of_route` (joint ≤ 4271/2 from sched, pos, dom, hX; helpers fixed) | main, Uniform2752InteriorFoldRoute; ticks, spill ceilings and the 21,114 `caseT` checks proved in Uniform2752InteriorFoldJoint | proved | J1–J3 |
| `LargePort.heavy_of_retained` (hH1 from four retained estimates) | `bramcohen/w2-retained-land` `88460e5c68`, Uniform2752LargeRetained (queue PASS `20261229T193050-bramcohen-w2-retainedland`) | branch | H1–H3 |
| `hH1_of_inputs` (older form: Rp, hR, sweeps, helpers, rest, hm, hf) | main, Uniform2752HeavyBillParts | proved | same physical content as H1–H3 |
| `ReaderCharge.physicalReader` (Reader2752 a Q) | main, Uniform2752ReaderPhysical | proved | R1–R10 |
| `installedPath2752` (R10 sum form) | main, ReaderPath2752 | proved | R10 estimates |
| `coupledFour2752` (Coupled from the four-family gate) | main, ReaderGate2752 | proved | R7 |
| `ReaderTop.top_of_path` (R11) | main, Uniform2752ReaderTop | proved | R8, R10 |
| `images2752_complete` (C) | main, SecurityClose2752 | proved | K, S11, A4, A5 |
| `keyEvidenceOfTie`, `path_of_tie_at` | main, Top2752KeygenEvidence | proved | the `Tie` (K) |

## Leaves

### Top

| ID | Leaf (exact target) | Status | Evidence |
|---|---|---|---|
| RANK | `Fact (RankStepHoldsNarrow sharedEBank)` | (a) | `rankStepHoldsNarrow_fact` from `RankCert.fullSlicesHold`, [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| G | `hkg : ∀ h sk, 380724 ≤ calls h (machinePrograms images2752 .keygen sk)` | (a) | `Alias29.U2752.KeygenFloor.hkg` from `keygen_prefix`, [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |

### Low bill (hM1)

| ID | Leaf | Status | Evidence |
|---|---|---|---|
| L | `lateSum ≤ 1144` | (a) | `lateSum2752` from `lateDirect2752`, `lateBatched2752`, [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| Z | `CommonPairRows`: `commonPairRow t ≤ pairCap t` at the 26 loads 3…28, total 1016.573717 | (b) | `opus-f1-common` `ed99052cad`. `commonPairRow_le` (Uniform2752RetainCommonFee) and `commonPairRow_le_int` (Uniform2752RetainPairPrices) reduce each row to one integer evaluation at `pairTicks`. The 26 evaluations are left. Queue: `20261229T194146-opus-f1-feestack1` (RetainCommonFee and others) is waiting; no PASS job covers RetainCommonFee yet. Math: [RetainGrouped2752](RetainGrouped2752.md), RetainAssembly2752.md (on `opus-f1-common`) |
| W1 | 69 walk receipts on the fixed grid, three per load 6…28 (`Receipt.paid`, room, `Receipt.sound`) | (c) | [WalkPort2752](WalkPort2752.md). No `Receipt.paid` on main or any branch |
| W2 | `Reuse.Check` and `ready` at the W1 cuts | (a) | `check_grid`, `ready_grid`, [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean) |
| W3 | `dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906/10^6` (natural terminal, walks 6…28) | (c) | [WalkPort2752](WalkPort2752.md), [RetainJointPort2752](RetainJointPort2752.md). On main, `dutyPrice … ≤ T` appears only as a hypothesis (Uniform2752LocalFourM1, Uniform2752ChainWarmFour). No `terminalOfRows` anywhere |
| J1 | interior plan, paths and cover: `sched`, `pos`, `dom` on `D ∧ Helpers.A` | (c) | [BandCover2752](BandCover2752.md), [BandPort2752](BandPort2752.md). Main has the interfaces `PathsAt`, `PathsAt.dom` (Uniform2752InteriorBandSchedule) and `dom_of_choice` (Uniform2752InteriorFoldDom), but no constructed plan. [VacuityAudit16_2752](VacuityAudit16_2752.md) §2.3 lists the missing producers |
| J2 | physical `Sound f sched` per selected case: programs, recurrence, evaluation, whole-fibre price | (c) | [BandPort2752](BandPort2752.md) (DrawPaid, paidSound). Main interfaces: `BandProof`, `sound_of_programs`, `physical_program`. No DrawPaid or paidSound anywhere |
| J3 | `hX`: for each of the 21,114 cases, the schedule average ≤ `caseX / (u^q · 2^200)` (`Certified f` for the kernel) | (c) | [Uniform2754WorkerThreeInteriorFoldPlan](Uniform2754WorkerThreeInteriorFoldPlan.md) §§4–5. The tick side (`caseT`, `case_total`) is proved on main. The per-case kernel certificates are not on origin. `Sound.hX` (Uniform2752InteriorBandAssembly) joins J2 and J3 |

### Heavy bill (hH1)

These are the four hypotheses of `heavy_of_retained`. They are probability
estimates at each live width and load.

| ID | Leaf | Status | Evidence |
|---|---|---|---|
| H1 | `sweepRetained`: loads ≥ 46, `W·(sweepCharge + Pr[regular ∧ sweepAllowed]) ≤ sweepTicks` | (c) | [LargePort2752](LargePort2752.md), [Uniform2754WorkerThreeEarlySweep](Uniform2754WorkerThreeEarlySweep.md). Main has 57 general-purpose `Uniform2752LargeSweep*` modules (`add3be8681`, donor estimates), but no supplier of this statement |
| H2 | `firstRetained`: loads < 46, dates 0…25 plus `spillS` ≤ `firstPrice` | (c) | [LargePort2752](LargePort2752.md), [Uniform2754WorkerThreeSplitAudit2752](Uniform2754WorkerThreeSplitAudit2752.md) |
| H2m | `middleRetained`: dates 26…35 ≤ `midPrice` | (c) | [LargePort2752](LargePort2752.md), [Uniform2754WorkerThreeLarge](Uniform2754WorkerThreeLarge.md) §2 |
| H3 | `finalDate`: dates 36…43, `W·Pr[deepAt j] ≤ dateCap` | (c) | [Uniform2754WorkerThreeHighTerminal2752](Uniform2754WorkerThreeHighTerminal2752.md) §5 |

### Reader (R)

These are the inputs of `physicalReader` at every admissible `a` and `Q`.

| ID | Leaf | Status | Evidence |
|---|---|---|---|
| R1 | `domain : runDomain2752 a ⊆ D` and the rows `Ut Us Ub Uo` on all arguments | (c) | [ReaderFirstPass2752](ReaderFirstPass2752.md), [ReaderPreparation2752](ReaderPreparation2752.md). `UpperRow` and `OwnerRow` are structures on main |
| R2 | `ft fs fb fo` (UpperFacts at layers 3, 2, 1 and OwnerFacts), except `issue` | (c) | [ReaderFirstPass2752](ReaderFirstPass2752.md) |
| R3 | `UpperFacts.issue` at three layers, `OwnerFacts.issue` | (c) | [ReaderFirstPass2752](ReaderFirstPass2752.md) |
| R4 | the tags `T`, `rep`, `hu`, `full` (common preparation) | (c) | [ReaderPreparation2752](ReaderPreparation2752.md) |
| R5 | `rows : RowsPremise D Ut Us Ub Uo` | (c) | [LeanRemaining2752](LeanRemaining2752.md) row R5 (the proposed `rowsPremise_any` exists nowhere). The checklist notes that the identity record satisfies `RowsPremise`, so its content is to be restated |
| R6 | `panels`, services, decoders and terminal replay (the `PhysicalTag` slots) | (c) | [ReaderService2752](ReaderService2752.md) |
| R7 | the `ReaderGate` fields: placement `hD hQ hR hU cw`, disjointness `rs us`, `pl`, installation, other rule | (b) | Main has the producers ReaderPlace2752, ReaderPlaceFill2752, ReaderGateDisj2752, ReaderGateOff2752 and ReaderUpperCells2752. Branch `opus-h1-fill` `61d53bd804` adds the placement producer for `installed_match` (queue PASS `20261229T155436-opus-h1-fill2`). No `ReaderGate` value is built. Math: [ReaderMixture2752](ReaderMixture2752.md) §4 |
| R8 | `transfer : win a Q ≤ FAILURE + biasFactor · gridMean X` (uses C) | (c) | [ReaderTop2752](ReaderTop2752.md) (1). The proposed `installedWin2752` exists nowhere |
| R9 | the `GridBounds` producers: `lastWriter`, the call-floor fit `fits`, `StepsOff`, `signal`, the per-exterior block bounds | (b) | `ReaderSupply2752` on main proves `prefix_agree`, `earliestI` (launch `I`) and `residual_blocks` from these. Branch `bramcohen/gemini-w14-r9` `23348c9ae1` has `ReaderResidual2752`; no queue job. Math: [ReaderGuards2752](ReaderGuards2752.md) §§3–4 |
| R10 | the ReaderPath §3 estimates `E D₀ ≤ E H₀`, `E M ≤ γ E Z`, `E A ≤ E Hu` and the pointwise budget (3) | (c) | [ReaderPath2752](ReaderPath2752.md) §3; consumed by `installedPath2752` |
| F | each counted successful sign makes ≥ 3217187 raw calls (feeds R9 `fits`) | (c) | [Uniform2754WorkerThreeSignCallFloor2752](Uniform2754WorkerThreeSignCallFloor2752.md) |

### Completeness (C, consumed by R8)

These are the inputs of `images2752_complete`. For S11 and A5, see
finding 1: both are written only for `SignerLog`.

| ID | Leaf | Status | Evidence |
|---|---|---|---|
| K | keygen `plan`, `budget`, `fits`, `path` (K1–K4): one `KeygenTie.Tie sk` per key | (b) | `opus-d1-keytie` `47fc333717`, Top2752KeygenTieFull: `tie sk` with no input, `tie_hm`, `tie_fits`, `keyEvidence`, `total_2752`, `off_lost_2752` (queue PASS `20261229T191504-opus-d1-keytie10`, 980 modules). Math: [KeyEvidence2752](KeyEvidence2752.md) |
| S1–S2 | `fuel = 2^25`, `slots = 26` | (a) | fixed by `Signer.Issuance.signing`, [SignIssuePaths2752](../../src/SignIssuePaths2752.lean) |
| S8–S10 | `wire`, `query = Issued.SplitSalt.ask`, `accepts` | (a) | `Signer.IssueWire.wire`, `accepts`, [SignIssueWire2752](../../src/SignIssueWire2752.lean) |
| S12 | `verify : Issued.Verify images2752 wire h m pk (ask m) (accepts h m pk)` | (a) | `Signer.IssueWire.verify`, [SignIssueWire2752](../../src/SignIssueWire2752.lean) |
| S11 | `issue`: `Issuance.Paths` (a `Tree` and `Visits` for every key and message) | (b) | For SignerLog: `bramcohen/carbon-a1-caporders` `1554cf5e30`, SignLogIssuance2752 (`loop'`, `signing'`), with named inputs `Visits'`, `entry` and `loaded`. For `Signer.image` no supplier of `Paths` exists. Math: [VacuityAudit10_2752](VacuityAudit10_2752.md) §2.2, [FSOwnerRedesign2752](FSOwnerRedesign2752.md) |
| A4 | `key`: the `Plan.lost_bound` inputs `D`, `covers`, `x`, `onMiss` for `KeygenTie.plan.lost` at 717/2¹⁴² (`key_direct` is proved) | (c) | [JoinTails2752](JoinTails2752.md) (HT3 pair bounds, refereed HOLDS). `JoinAll.other_le` is on main, but no theorem supplies these four arguments. SignLogComplete2752 keeps them as named inputs |
| A5 | `tail`: per-message `Pr[good key ∧ output = none] ≤ 2^-395` (`TargetStages.tail`: rows and cover) | (b) | `bramcohen/carbon-a1-caprows` `3f991524b2` (SignLogCapTail2752, `cap_tail_lt`; queue PASS `20261229T184111-carbon-a1-caprows-tail`). `bramcohen/carbon-a1-caporders` `1554cf5e30` is queued (`20261229T195551-carbon-a1-caporders-nondraw`, waiting). The covers are on `bramcohen/w10-logcap-owner` `e94fbc8b42`. [CapCoverAudit2752](CapCoverAudit2752.md) §1: no `CapStageModel` exists at the visit the covers use, so `cap_tail_lt` cannot yet be applied. Math: [CapRowsAudit2752](CapRowsAudit2752.md), SignLogTarget2752.md (on the carbon branches) |
| A-budget | `eK + 2^256 · eT ≤ FAILURE` at eK = 2047/2¹³⁹, eT = 2^-395 | (a) | `frames_only_budget`, [HonestPointwise](../../src/HonestPointwise.lean) |

## How this was read

* On main, the cited declarations were read at their statements. On the
  branches, every `src/` and `docs/` file that differs from main was
  indexed, and each proposed declaration of
  [LeanRemaining2752](LeanRemaining2752.md) was searched for by name and
  by conclusion. Modules whose names contain the scan names reserved to
  other lanes were not read.
* A branch row reports what the module states. Whether its premises can
  hold is the referee's question. For the capped-tail rows, see
  [CapRowsAudit2752](CapRowsAudit2752.md) and
  [CapCoverAudit2752](CapCoverAudit2752.md).
* Shas that exist only in workers' local repositories are not on origin
  and are not counted here. Examples are the interior kernel certificates
  and the retain fee stack in the queue.
