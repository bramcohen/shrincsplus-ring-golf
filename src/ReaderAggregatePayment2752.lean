import ReaderFullPayment2752
import ReaderSignedPayment2752

/-! Apply the signed allowance construction of ReaderOuterCount2752.md
to the full payments of ReaderReprice2752.md. -/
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment
  (allowance balance middle total base sufficient)

/-- Nonsuffix data and the one aggregate launch inequality. -/
structure AggregateInputs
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
      (I ω.1 a' s' ∨ L ω.1 a' s') False (fullEvent S ω.1 a' s') point2752 (xsA ω a' s') (yA ω a' s') (Q - 6)
  signal : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s' j) →
    (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a' s')
        (gridDestP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
        (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) i =
      Run (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i) →
    Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752
      (xsA ω a' s') (yA ω a' s') →
    fullEvent S ω.1 a' s'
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
  j0 : ∀ ω, 0 ≤ Jx ω
  launch : (∑ ω, ∑ j, ∑ k, ind (I ω j k)) ≤
    base (S.P.space (Q - 6)) + 119808 * floorQ *
      total (allowance S.B.usable Jx D0 M A (fullPayment S))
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

/-- The actual desk supplies the fee and event, including at absent tags.
The remaining columns are explicit functions of the four input counts. -/
def remaining_of_aggregate (L : AggregateInputs a Q input sel proj S) :
    RemainingReaderHypotheses a Q input sel proj S := by
  have pay := sufficient S.B.usable L.Jx L.D0 L.M L.A (fullPayment S) L.m0 L.launch
  let R : BeforeBids a Q input sel proj S := {
    fee := fullPayment S
    η := fullEvent S
    idle := fun i ht => by
      have h : tagAt S (i.1, i.2.1, i.2.2) = none := ht
      simp [fullPayment, fullEvent, h, ind]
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
    H0 := L.D0
    Z := middle L.M
    Hu := L.A
    Kc := allowance S.B.usable L.Jx L.D0 L.M L.A (fullPayment S)
    star := balance L.Jx L.D0 L.M L.A (fullPayment S)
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
    z0 := pay.z0
    j0 := L.j0
    eD := pay.eD
    eM := pay.eM
    eA := pay.eA
    budget := pay.budget
    hI_pop := pay.hI_pop
    hKb := pay.hKb
    hL_pop := L.hL_pop }
  exact completeAtFull S R rfl rfl

#print axioms remaining_of_aggregate
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
