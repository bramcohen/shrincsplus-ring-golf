import ReaderReprice2752

/-! R.13.3. Work at the outer price interface so the opportunity
counts need not be the hit-dependent r6Kind counts. See ReaderReprice2752.md. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (Tail Branch P)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open _root_.Alias29.TableRun (erun)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab tab)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752 legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask
  (avgKeys nu productFail layoutDeep upperHiTop upperHiSuffix upperHiBranch UpperRow OwnerRow
   L2752 W2752)
open Uniform2754.Compiler.Tape.ReaderService (Desk Bid)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidBase paidBase_ft paidBase_fs paidBase_fb paidBase_fo)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation
  (gridTag gridObs observation_count_le suffix_bill)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Channel (states)
open Uniform2754.Compiler (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp ind GridData gridServiceP gridDestP gridIEP key Run IsSign
   IGen ILaunch StepsOff HitDQ HitMid HitUp J readerGamma readerGamma')
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier renaming Var → SupplierVar
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (runTrial IssuedEvidence directScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank extra sites trials messages)
open scoped ENNReal Classical BigOperators
noncomputable section

namespace Reprice

/-- The fields of RemainingReaderHypotheses independent of the choice of bids. -/
structure BeforeBids
    (a : ShrincsGolf.Adversary signSub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → _root_.Uniform2752.Reader.Prep.Draw)
    (proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B)
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _)) : Type 1 where
  /-- Fee `fee` and bad event `η` on `Ω := S.P.space (Q - 6)`. -/
  fee : PairValues (S.P.space (Q - 6))
  η : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  /-- Idle copies pay zero fee and trigger no `η`. -/
  idle : ∀ i : ReaderCharge.PairGrid (S.P.space (Q - 6)),
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none →
      fee i.1 i.2.1 i.2.2 + ind (η i.1 i.2.1 i.2.2) = 0
  /-- Installed `GridData` placement pinned to `S.B`, step-agreement `IssuedEvidence` (`D4`),
  and residual inequalities on `S.P.space (Q - 6)`. -/
  GD : GridData images2752.sizes Empty SupplierVar {ω : S.P.space (Q - 6) // S.B.usable ω}
  Tf : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    ShrincsGolf.Query → BitVec 256
  hΔ : GD.Δ = S.B.layer
  hgate : GD.gate Tf = S.B.gate
  Keep : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  I : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  L : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  y : _root_.Alias29.U2754.Digest.Answer
  Active : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) → ℕ → Prop
  hAct : ∀ ω a' s' i, Active ω a' s' i →
    letI := S.memberTab
    (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Active i
  issued :
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)
  Fits : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) → ℕ → Prop
  xsA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    List _root_.Alias29.U2754.Digest.Answer
  yA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    _root_.Alias29.U2754.Digest.Answer
  D0 : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  M : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  A : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  H0 : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Z : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Hu : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Kc : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  star : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Jx : S.P.space (Q - 6) → ℚ
  x1 : ∀ ω a' s', S.B.score a Q ω a' s' ≤ 1
  hX : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    S.B.score a Q ω.1 a' s' ≤ ind (Keep ω.1 a' s')
  fits : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s' j) →
    ∀ i < Q - 6, IsSign (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i → Fits ω a' s' i
  hIL : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ILaunch (machinePrograms images2752) (key a' s')
      (gridDestP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
      (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6)
      (gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s') (Active ω a' s') (Fits ω a' s') → I ω.1 a' s'
  so : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    StepsOff (machinePrograms images2752) (key a' s')
      (gridDestP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
      (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω)
      (fun _ => 1) (Keep ω.1 a' s') (gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
      (IGen (key a' s') (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6)) False
      (I ω.1 a' s' ∨ L ω.1 a' s') False (η ω.1 a' s') point2752 (xsA ω a' s') (yA ω a' s') (Q - 6)
  signal : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s' j) →
    (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a' s')
        (gridDestP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
        (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) i =
      Run (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i) →
    Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752
      (xsA ω a' s') (yA ω a' s') →
    η ω.1 a' s'
  hD0 : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω) (GD.Q ω) (GD.zavail ω) i) ≤ D0 ω.1 a' s'
  hM : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω) (GD.M ω) (GD.hid ω) i) ≤ M ω.1 a' s'
  hA : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω) (GD.U ω) i) ≤ A ω.1 a' s'
  hJ : ∀ ω : {ω : S.P.space (Q - 6) // S.B.usable ω},
    (J (states (S.B.labels ω) (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (Q - 6)) : ℚ) ≤ Jx ω.1
  d0 : ∀ ω a' s', 0 ≤ D0 ω a' s'
  m0 : ∀ ω a' s', 0 ≤ M ω a' s'
  a0 : ∀ ω a' s', 0 ≤ A ω a' s'
  z0 : ∀ ω a' s', 0 ≤ Z ω a' s'
  j0 : ∀ ω, 0 ≤ Jx ω
  eD : (∑ ω, ∑ a', ∑ s', D0 ω a' s') ≤ ∑ ω, ∑ a', ∑ s', H0 ω a' s'
  eM : (∑ ω, ∑ a', ∑ s', M ω a' s') ≤ readerGamma * ∑ ω, ∑ a', ∑ s', Z ω a' s'
  eA : (∑ ω, ∑ a', ∑ s', A ω a' s') ≤ ∑ ω, ∑ a', ∑ s', Hu ω a' s'
  budget : ∀ ω a' s', floorQ * Jx ω + H0 ω a' s' + readerGamma' * Z ω a' s' +
    Hu ω a' s' + floorQ * star ω a' s' ≤ fee ω a' s'
  hI_pop : (∑ ω, ∑ a', ∑ s', ind (I ω a' s')) ≤
    ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) / 2 ^ 1500 +
      119808 * floorQ * ∑ ω, ∑ a', ∑ s', Kc ω a' s'
  hKb : ∀ ω, 119808 * (∑ a', ∑ s', Kc ω a' s') ≤ (∑ a', ∑ s', star ω a' s') +
    119808 * (∑ a', ∑ s', M ω a' s') +
      3115008 * 2 ^ 40 * ((2 ^ 128 : ℕ) * (2 ^ 128 : ℕ) : ℚ) * ind (¬ S.B.usable ω)
  hL_pop : (∑ ω, ∑ a', ∑ s', ind (L ω a' s')) ≤
    ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) * (6 * (Q - 6 : ℕ) * floorQ ^ 2)

variable
    {a : ShrincsGolf.Adversary signSub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → _root_.Uniform2752.Reader.Prep.Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (projected)
open Uniform2754.Compiler.Tape.ReaderService (Priced)

variable (L : BeforeBids a Q input sel proj S)

def opportunityTest
    (r : (ConcretePopulationSpec.tg a Q input sel).T.B × ReaderLeaf.DeskKey → Fin 14) : Prop :=
  ReaderLeaf.rowTest (machinePrograms images2752) a (Q - 2) proj.leaf
    (fun x : Present S => x.val.1)
    (fun x => selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) x.val.1)
    (fun x => obs S x.val.2)
    (fun x => L.η x.val.2.1 x.val.2.2.1 x.val.2.2.2) r
    (fun x => L.fee x.val.2.1 x.val.2.2.1 x.val.2.2.2)

/-- Only the two suffix fields need work after choosing the bids. The
budget, idle equality and event in the conclusion come from L unchanged. -/
theorem remaining_of_opportunities
    {r : (ConcretePopulationSpec.tg a Q input sel).T.B × ReaderLeaf.DeskKey → Fin 14}
    (ok : opportunityTest S L r) :
    ∃ bids, (∀ b, Priced ((projected proj.leaf bids).desk b).quote) ∧
      ∃ H : RemainingReaderHypotheses a Q input sel (projected proj.leaf bids) (reprice S bids),
        H.fee = L.fee ∧ H.η = L.η := by
  obtain ⟨bids, fit, pays, marks⟩ := ReaderLeaf.sufficient_rows
    (machinePrograms images2752) a (Q - 2) proj.leaf
    (fun x : Present S => x.val.1)
    (fun x => selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) x.val.1)
    (fun x => obs S x.val.2)
    (fun x => L.η x.val.2.1 x.val.2.2.1 x.val.2.2.2) r
    (fun x => L.fee x.val.2.1 x.val.2.2.1 x.val.2.2.2) ok
  refine ⟨bids, ReaderLeaf.bid_priced proj.leaf bids fit, {
    fee := L.fee
    η := L.η
    idle := L.idle
    hfee := fun b₀ b i ht => ?_
    hη := fun b₀ b i ht => ?_
    GD := L.GD
    Tf := L.Tf
    hΔ := L.hΔ
    hgate := L.hgate
    Keep := L.Keep
    I := L.I
    L := L.L
    y := L.y
    Active := L.Active
    hAct := L.hAct
    issued := L.issued
    Fits := L.Fits
    xsA := L.xsA
    yA := L.yA
    D0 := L.D0
    M := L.M
    A := L.A
    H0 := L.H0
    Z := L.Z
    Hu := L.Hu
    Kc := L.Kc
    star := L.star
    Jx := L.Jx
    x1 := L.x1
    hX := L.hX
    fits := L.fits
    hIL := L.hIL
    so := L.so
    signal := L.signal
    hD0 := L.hD0
    hM := L.hM
    hA := L.hA
    hJ := L.hJ
    d0 := L.d0
    m0 := L.m0
    a0 := L.a0
    z0 := L.z0
    j0 := L.j0
    eD := L.eD
    eM := L.eM
    eA := L.eA
    budget := L.budget
    hI_pop := L.hI_pop
    hKb := L.hKb
    hL_pop := L.hL_pop }, rfl, rfl⟩
  · let x : Present S := ⟨(b, i), ht⟩
    exact (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (pays x))).trans
      (ReaderCharge.cast_sum_le _ univ)
  · exact marks (⟨(b, i), ht⟩ : Present S)

#print axioms remaining_of_opportunities
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
