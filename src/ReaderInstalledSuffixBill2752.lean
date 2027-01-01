import Uniform2752ReaderInputs2752
import Uniform2752NonceProducedAgreement2752
import ReaderInstalledLiveFees2752
import Uniform2752NonceCounted
import Uniform2752ReaderBill

/-! # Suffix bill coupling and final `RemainingReaderHypotheses` assembly (`4.4`, `4.5`)

Defines `ConcreteDirectSpec` (Catch C2) and constructs `RemainingReaderHypotheses a Q sel proj S`
(`remainingReaderHypotheses_of_spec`) by composing:
* `ReaderMaskAccepted2752` (`place_eq_picked`, `hlive_of_kept`, `maskExcludes_of_census`),
* `Uniform2752NonceProducedAgreement2752` (`issuedEvidence_of_direct` on `S.back`),
* `ReaderInstalledWalkGates2752` (`installedGridData`, `installedTf`, `hΔ`, `hgate`, `x1`, `hX`,
  `fits`, `hIL`, `drawCharge_at` for per-`ω` `hKb`),
* `ReaderInstalledLiveFees2752` (`hD0`, `hM`, `hA`, `hJ`, `d0..j0`, `eD`, `eM`, `eA`, `budget`),
* `SignedRow.countedPopulation` (`hI_pop`) and `ServiceTag.charge_bill` (`hfee`, `hη`, `idle`).

Every field of `ConcreteDirectSpec` is cited to its owning Census row:
* `h_catalog`, `h_prod`: Rows `4.5.4` / `5.7.2–4` (traced catalog and field agreement).
* `h_act_sub`, `h_excl`: Row `4.5.7` / `8.2.7.5.2.5` (Catch C1 accepted-mask inclusion & exclusions).
* `h_direct_agree`, `upper_basis`, `h_upper_rows`, `h_rank_ev`: Row `4.4` / `1.1.1.13.4` (`countedPopulation`).
* `kindAt`, `rowAt`, `h_kind_row`, `h_seed_le`, `h_star_le`: Rows `4.4.1–2` (R6 8-kind classifier).
* `h_eD_fib`, `h_eM_fib`, `h_eA_fib`: Rows `4.4.3–5` (pre-answer usable-fibre hit bounds).
* `η_ev`, `L_ev`, `xsA`, `yA`, `h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`,
  `h_release`, `h_links`: Rows `4.4.7`, `4.5` (`PhysicalTag.at_suffix`, `VerifierRelease`, `hL_pop`).
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config erun signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (images2752 SignerLog)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidFocusedCalls)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp LiveKind liveJ liveH0 liveZ liveHu liveStar rowFee ind readerGamma readerGamma')
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

/-- Concrete soundness invariants of `(proj, S.d)` closing `RemainingReaderHypotheses` (Catch C2).
Each field is owned by the Census row cited in its docstring. -/
structure ConcreteDirectSpec
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (low : 380724 ≤ Q) (hi : Q - 2 ≤ 2 ^ 127)
    (sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidFocusedCalls (D := domain a Q) (bank a Q))).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (Ut₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Us₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Ub₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Uo₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))) k)) → Draw)
    (proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (Ut₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
      (Us₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
      (Ub₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
      (Uo₀ (paidFocusedCalls (D := domain a Q) (bank a Q))) (bank a Q)
      (paidFocusedCalls (D := domain a Q) (bank a Q)) sel).T.B)
    (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _)) : Type 1 where
  /-- Row `4.5.4`: `d.catalog` is the deterministic traced `routedRows` catalog on `domain a Q`. -/
  h_catalog : ∀ mem,
    letI := S.memberTab
    S.d.catalog mem =
      CatalogMatch.routedRows (sourceOfDirect S.d (bank a Q) Q mem) (domain a Q)
  /-- Row `4.5.7` (Catch C1): physical cache activity implies tag-level `accepted` (`Census.keep`). -/
  h_act_sub : ∀ mem p,
    letI := S.memberTab
    (compiled S.rows Q mem).menu.active p → S.d.accepted mem p
  /-- Row `4.5.7` / `8.2.7.5.2.5`: reached `paidSplit` failure excludes stage-`f` addresses from `accepted`. -/
  h_excl : ∀ (z : carrier S.rows Q (sites a Q) × Half × Half)
    (u : S.B.usable z.1) (m : ShrincsGolf.Message),
    letI := S.memberTab
    let mem := indexAt S.rows Q (sites a Q) S.back ⟨z.1, u⟩
    OpeningWinner.MaskExcludes (runTrial S.rows Q (sites a Q) S.back (trials a Q) z)
      (S.d.accepted mem) (S.rows mem).signing.pair m
  /-- Rows `4.5.4` / `5.7.2–4`: two traced receipts at the same literal ticket agree on `Receipt.Fields`. -/
  h_prod : ∀ mem,
    letI := S.memberTab
    ReturnChoice.Source.ProducedAgreement (sourceOfDirect S.d (bank a Q) Q mem) (domain a Q)
  /-- Row `4.4` (Catch C3): `DirectAgreement`, `UpperRows`, and `RankEvidence` feeding `countedPopulation`
  and pointwise `drawCharge_at` on the shared `(S.rows, S.back, S.readout)`. -/
  h_direct_agree :
    letI := S.memberTab
    DirectAgreement S.d (bank a Q) Q (sites a Q) S.back (trials a Q) S.readout
  upper_basis :
    letI := S.memberTab
    Physical.UpperBasis (PoolReadout.Basis a (Replicas S.rows Q (sites a Q)))
  h_upper_rows :
    letI := S.memberTab
    UpperRows S.rows Q (sites a Q) S.back (fun z => (S.readout.index z).1) upper_basis
  h_rank_ev :
    letI := S.memberTab
    RankEvidence S.rows Q (sites a Q) S.back (trials a Q)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index (bank a Q)
      PoolReadout.secret
      (directCache S.d (bank a Q) Q (sites a Q) S.back (trials a Q)
        S.readout h_direct_agree)
  /-- Rows `4.4.1–2`: R6 8-kind step classifier alignment. -/
  kindAt : {ω : S.P.space (Q - 6) // S.B.usable ω} → ℕ → Option LiveKind
  rowAt : {ω : S.P.space (Q - 6) // S.B.usable ω} → ℕ → Fin 14
  h_kind_row : ∀ ω i, i < Q - 6 → ∀ k, kindAt ω i = some k → rowAt ω i = k.row
  h_seed_le : ∀ ω,
    (J (states (S.B.labels ω) (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (Q - 6)) : ℚ) ≤
      liveJ (kindAt ω) (Q - 6)
  h_star_le : ∀ ω a' s',
    drawStars S.B ω.1 a' s' ≤ liveStar (kindAt ω) (Q - 6)
  /-- Rows `4.4.3–5`: pre-answer usable-fibre hit bounds (`eD`, `eM`, `eA`). -/
  h_eD_fib :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    (∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half,
      ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω)
        (GD.Q ω) (GD.zavail ω) i)) ≤
    ∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveH0 (kindAt ω) (Q - 6)
  h_eM_fib :
    (∑ ω : {ω // S.B.usable ω}, ∑ a' : Half, ∑ s' : Half, drawMids S.B ω.1 a' s') ≤
    readerGamma * ∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveZ (kindAt ω) (Q - 6)
  h_eA_fib :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    (∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half,
      ind (∃ i < Q - 6, HitUp (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω)
        (GD.U ω) i)) ≤
    ∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveHu (kindAt ω) (Q - 6)
  /-- Rows `4.4.7` & `4.5`: suffix fee/hit coupling (`PhysicalTag.at_suffix`), `VerifierRelease`,
  and `hL_pop` verifier link collision bound. -/
  η_ev : S.P.space (Q - 6) → Half → Half → Prop
  L_ev : S.P.space (Q - 6) → Half → Half → Prop
  xsA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Half → Half →
    List _root_.Alias29.U2754.Digest.Answer
  yA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Half → Half →
    _root_.Alias29.U2754.Digest.Answer
  h_usable_tag : ∀ i : ReaderCharge.PairGrid (S.P.space (Q - 6)),
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none → ¬ S.B.usable i.1
  h_η_off : ∀ i : ReaderCharge.PairGrid (S.P.space (Q - 6)),
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none → ¬ η_ev i.1 i.2.1 i.2.2
  h_suffix_fee : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) (hu : S.B.usable i.1),
    let D := domain a Q
    let hb := bank a Q
    let C := paidFocusedCalls (D := D) hb
    let tg := tagInputs2752 D (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) hb C sel
    let F := productFail (L2752 D) (W2752 (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C))
    let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
    letI : Nonempty (Fin S.dk.N) := S.neFin
    let u := gridObs _ _ a D Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ _ a D Q (Fin S.dk.N) S.P S.tagRow i = some b →
      rowFee (rowAt ⟨i.1, hu⟩) (Q - 6) ≤ s.rateSum g u
  h_suffix_hit : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))),
    let D := domain a Q
    let hb := bank a Q
    let C := paidFocusedCalls (D := D) hb
    let tg := tagInputs2752 D (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) hb C sel
    let F := productFail (L2752 D) (W2752 (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C))
    let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
    letI : Nonempty (Fin S.dk.N) := S.neFin
    let u := gridObs _ _ a D Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ _ a D Q (Fin S.dk.N) S.P S.tagRow i = some b →
      η_ev i.1 i.2.1 i.2.2 → s.marked g u
  h_release : ∀ (ω : {ω // S.B.usable ω}) a' s',
    letI := S.memberTab
    let w := runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')
    StepsOff (machinePrograms images2752) (key a' s')
      (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
      (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω)
      (fun _ => 1) w.Keep
      (gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
      (IGen (key a' s') (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6))
      False (w.I ∨ L_ev ω.1 a' s') False (η_ev ω.1 a' s') point2752
      (xsA ω a' s') (yA ω a' s') (Q - 6) ∧
    (w.Keep →
      ¬ IGen (key a' s') (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s' j) →
      (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a' s')
          (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
          (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) i =
        Run (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752
        (xsA ω a' s') (yA ω a' s') →
      η_ev ω.1 a' s')
  h_links :
    (∑ ω, ∑ a', ∑ s', ind (L_ev ω a' s')) ≤
      ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (Q - 6 : ℕ) * floorQ ^ 2)

/-- Master Stage-4 closure of `RemainingReaderHypotheses` (`4.4` + `4.5`) on `S.P.space (Q - 6)`.
Discharges `GD`, `Tf`, `hΔ`, `hgate`, `hAct`, `issued`, `x1`, `hX`, `fits`, `hIL`, `hD0`, `hM`,
`hA`, `hJ`, `d0..j0`, `eD`, `eM`, `eA`, `budget`, `hI_pop`, `hKb`, `hL_pop`, `idle`, `hfee`, `hη`,
`so`, and `signal` from `ConcreteDirectSpec`. -/
def remainingReaderHypotheses_of_spec
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidFocusedCalls (D := domain a Q) (bank a Q))).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (Ut₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Us₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Ub₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Uo₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (Ut₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
      (Us₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
      (Ub₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
      (Uo₀ (paidFocusedCalls (D := domain a Q) (bank a Q))) (bank a Q)
      (paidFocusedCalls (D := domain a Q) (bank a Q)) sel).T.B}
    {S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _)}
    (spec : ConcreteDirectSpec a Q low hi sel proj S) :
    RemainingReaderHypotheses a Q sel proj S :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  let Tf := WalkGates.installedTf S.rows Q (sites a Q) S.back
  let hΔ : GD.Δ = S.B.layer := WalkGates.installedGridData_Δ S.rows Q (sites a Q) S.back
  let hgate : GD.gate Tf = S.B.gate := WalkGates.installedGridData_gate S.rows Q (sites a Q) S.back
  let issuedEv : IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) :=
    issuedEvidence_of_direct S.d (bank a Q) Q (sites a Q) S.back (trials a Q) (messages a Q)
      spec.h_catalog spec.h_act_sub spec.h_excl spec.h_prod
  let π := Physical.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
    PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index (bank a Q)
    (Physical.compute PoolReadout.secret)
  let Kc := Population.places π (marked π (clearIssue (runTrial S.rows Q (sites a Q) S.back (trials a Q))))
  let ev := directCache S.d (bank a Q) Q (sites a Q) S.back (trials a Q)
    S.readout spec.h_direct_agree
  let loc := cacheOfSupplier S.rows Q (sites a Q) S.back (trials a Q)
    (fun z => (S.readout.index z).1) spec.upper_basis (bank a Q) spec.h_upper_rows ev
  let grid := cacheGrid S.rows Q (sites a Q) S.back (trials a Q)
    (fun z => (S.readout.index z).1) (bank a Q) (messages a Q)
    (directScan S.d (bank a Q) Q (sites a Q) S.back)
    (Physical.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index)
    PoolReadout.secret S.readout.destinationAt S.readout.secretAt S.readout.commonCoins
    loc issuedEv
  let copies := runCopy S.B (fun z => (S.readout.index z).1)
    (Physical.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index)
    (bank a Q) (Physical.compute PoolReadout.secret)
    (runTrial S.rows Q (sites a Q) S.back (trials a Q)) grid
  { fee := LiveFees.installedFee S.B spec.rowAt
    η := spec.η_ev
    idle := fun i hnone => by
      have hnu : ¬ S.B.usable i.1 := spec.h_usable_tag i hnone
      have hη0 : ind (spec.η_ev i.1 i.2.1 i.2.2) = 0 := by
        unfold ind
        rw [if_neg (spec.h_η_off i hnone)]
      unfold LiveFees.installedFee
      rw [dif_neg hnu, hη0, add_zero]
    hfee := fun b₀ b i htag => by
      have hu : S.B.usable i.1 := by
        by_contra hnu
        have hnone := S.idle_of_unusable i hnu
        rw [hnone] at htag
        cases htag
      unfold LiveFees.installedFee
      rw [dif_pos hu]
      have hcost := spec.h_suffix_fee b₀ b i hu htag
      exact (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hcost)).trans
        (ReaderCharge.cast_sum_le _ univ)
    hη := fun b₀ b i htag hηi => spec.h_suffix_hit b₀ b i htag hηi
    GD := GD
    Tf := Tf
    hΔ := hΔ
    hgate := hgate
    Keep := fun o a' s' => (runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, a', s')).Keep
    I := fun o a' s' => (runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, a', s')).I
    L := spec.L_ev
    y := 0
    Active := fun ω a' s' i =>
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Active i
    hAct := fun _ _ _ _ h => h
    issued := issuedEv
    Fits := fun ω a' s' i =>
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Fits i
    xsA := spec.xsA
    yA := spec.yA
    D0 := LiveFees.installedD0 S.B GD
    M := LiveFees.installedM S.B
    A := LiveFees.installedA S.B GD
    H0 := LiveFees.installedH0 S.B spec.kindAt
    Z := LiveFees.installedZ S.B spec.kindAt
    Hu := LiveFees.installedHu S.B spec.kindAt
    Kc := Kc
    star := LiveFees.installedStar S.B
    Jx := LiveFees.installedJx S.B spec.kindAt
    x1 := WalkGates.installedScore_le_one S.rows Q (sites a Q) S.back
    hX := WalkGates.installedScore_le_keep S.rows Q (sites a Q) S.back (trials a Q)
    fits := WalkGates.installedFits S.rows Q (sites a Q) S.back (trials a Q) (bank a Q)
      (directScan S.d (bank a Q) Q (sites a Q) S.back)
    hIL := WalkGates.installedHIL S.rows Q (sites a Q) S.back (trials a Q) (bank a Q)
      (directScan S.d (bank a Q) Q (sites a Q) S.back)
    so := fun ω a' s' => by
      rw [hΔ, hgate]
      exact (spec.h_release ω a' s').1
    signal := fun ω a' s' => by
      rw [hΔ, hgate]
      exact (spec.h_release ω a' s').2
    hD0 := LiveFees.installed_hD0 S.B GD
    hM := LiveFees.installed_hM S.B GD Tf hΔ hgate
    hA := LiveFees.installed_hA S.B GD
    hJ := LiveFees.installed_hJ S.B GD spec.kindAt hΔ spec.h_seed_le
    d0 := LiveFees.installed_d0 S.B GD
    m0 := LiveFees.installed_m0 S.B
    a0 := LiveFees.installed_a0 S.B GD
    z0 := LiveFees.installed_z0 S.B spec.kindAt
    j0 := LiveFees.installed_j0 S.B spec.kindAt
    eD := LiveFees.installed_eD S.B GD spec.kindAt spec.h_eD_fib
    eM := LiveFees.installed_eM S.B spec.kindAt spec.h_eM_fib
    eA := LiveFees.installed_eA S.B GD spec.kindAt spec.h_eA_fib
    budget := LiveFees.installed_budget S.B spec.kindAt spec.rowAt spec.h_kind_row spec.h_star_le
    hI_pop := (countedPopulation S.rows Q (sites a Q) S.back (trials a Q)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index (bank a Q)
      (messages a Q) (directScan S.d (bank a Q) Q (sites a Q) S.back)
      PoolReadout.secret S.readout.destinationAt S.readout.secretAt S.readout.commonCoins
      spec.upper_basis spec.h_upper_rows ev spec.h_rank_ev issuedEv
      (lostMass (productFail (L2752 (domain a Q))
        (W2752 (Ut₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Us₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Ub₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Uo₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))))
        (tagInputs2752 (domain a Q)
          (Ut₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Us₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Ub₀ (paidFocusedCalls (D := domain a Q) (bank a Q)))
          (Uo₀ (paidFocusedCalls (D := domain a Q) (bank a Q))) (bank a Q)
          (paidFocusedCalls (D := domain a Q) (bank a Q)) sel).T)
      S.count).1
    hKb := fun ω => WalkGates.drawCharge_at S.B π
      (clearIssue (runTrial S.rows Q (sites a Q) S.back (trials a Q))) copies ω
    hL_pop := spec.h_links }

#print axioms remainingReaderHypotheses_of_spec
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
