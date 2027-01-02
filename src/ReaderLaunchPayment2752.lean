import ReaderAggregatePayment2752
import ReaderInstalledSuffixBill2752
import Uniform2752PlayerPathKeepG

/-! Installed launch allocation from ReaderOuterCount2752.md. -/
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
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Supplier)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (runTrial IssuedEvidence directScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank extra sites trials messages)
open scoped ENNReal Classical BigOperators
noncomputable section

namespace Reprice

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment
  (allowance balance middle total base sufficient)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (event_nil ind_nonneg)
variable
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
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

/-- A middle hit is charged once even when several steps hit. -/
def oneMid (o : S.P.space (Q - 6)) (_j _k : Fin (2 ^ 128)) : ℚ :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  if hu : S.B.usable o then
    let ω : {ω // S.B.usable ω} := ⟨o, hu⟩
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω)
      (GD.M ω) (GD.hid ω) i)
  else 0

def capacity : ℚ :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  base (S.P.space (Q - 6)) + 119808 * floorQ *
    total (allowance S.B.usable (LiveFees.installedJx S.B GD)
      (LiveFees.installedD0 S.B GD) (oneMid S) (LiveFees.installedA S.B GD) (fullPayment S))

def forced (o : S.P.space (Q - 6)) (j k : Fin (2 ^ 128)) : Prop :=
  letI := S.memberTab
  S.B.usable o ∧ (runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, j, k)).I

def missed (o : S.P.space (Q - 6)) (j k : Fin (2 ^ 128)) : Prop :=
  letI := S.memberTab
  ∃ hu : S.B.usable o,
    let ω : {ω // S.B.usable ω} := ⟨o, hu⟩
    (runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, j, k)).Keep ∧
    ¬ IGen (key j k) (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) ∧
    (¬ ∃ i < Q - 6, gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω j k i) ∧
    (∀ i ≤ Q - 6, real (machinePrograms images2752) (key j k)
        (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω j k)
        (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) i =
      Run (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i) ∧
    ¬ fullEvent S o j k

variable (L : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop)

def alarm (o : S.P.space (Q - 6)) (j k : Fin (2 ^ 128)) : Prop :=
  forced S o j k ∨ (missed S o j k ∧ ¬ L o j k)

/-- Allocate uncovered trials outside L to the launch column. -/
def remaining_of_launch
    (issuedEv : letI := S.memberTab
                IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q))
    (launch : (∑ o, ∑ j, ∑ k, ind (alarm S L o j k)) ≤ capacity S)
    (small : (∑ o, ∑ j, ∑ k, ind (L o j k)) ≤
      ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (Q - 6 : ℕ) * floorQ ^ 2)) :
    RemainingReaderHypotheses a Q input sel proj S :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  let Tf := WalkGates.installedTf S.rows Q (sites a Q) S.back
  let hΔ : GD.Δ = S.B.layer := WalkGates.installedGridData_Δ S.rows Q (sites a Q) S.back
  let hgate : GD.gate Tf = S.B.gate := WalkGates.installedGridData_gate S.rows Q (sites a Q) S.back
  remaining_of_aggregate S {
    GD := GD
    Tf := Tf
    hΔ := hΔ
    hgate := hgate
    Keep := fun o a' s' => (runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, a', s')).Keep
    I := alarm S L
    L := L
    y := 0
    Active := fun ω a' s' i =>
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Active i
    hAct := fun _ _ _ _ h => h
    issued := issuedEv
    Fits := fun ω a' s' i =>
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Fits i
    xsA := fun _ _ _ => []
    yA := fun _ _ _ => 0
    D0 := LiveFees.installedD0 S.B GD
    M := oneMid S
    A := LiveFees.installedA S.B GD
    Jx := LiveFees.installedJx S.B GD
    x1 := WalkGates.installedScore_le_one S.rows Q (sites a Q) S.back
    hX := WalkGates.installedScore_le_keep S.rows Q (sites a Q) S.back (trials a Q)
    fits := WalkGates.installedFits S.rows Q (sites a Q) S.back (trials a Q) (bank a Q)
      (directScan S.d (bank a Q) Q (sites a Q) S.back)
    hIL := fun ω j k h => Or.inl ⟨ω.2,
      WalkGates.installedHIL S.rows Q (sites a Q) S.back (trials a Q) (bank a Q)
        (directScan S.d (bank a Q) Q (sites a Q) S.back) ω j k h⟩
    so := fun ω j k => by
      rw [hΔ, hgate]
      intro keep _ gen inputs agree _ upper _ miss
      exact (upper (Or.inl (Or.inr ⟨⟨ω.2, keep, gen, inputs, agree, miss⟩,
        fun l => upper (.inr l)⟩))).elim
    signal := fun _ _ _ _ _ _ _ hit => (event_nil point2752 0 hit).elim
    hD0 := LiveFees.installed_hD0 S.B GD
    hM := fun ω j k => by
      simp only [oneMid, dif_pos ω.2, le_refl]
    hA := LiveFees.installed_hA S.B GD
    hJ := LiveFees.installed_hJ S.B GD
    d0 := LiveFees.installed_d0 S.B GD
    m0 := fun o j k => by
      by_cases hu : S.B.usable o
      · simp only [oneMid, dif_pos hu]
        exact ind_nonneg _
      · simp only [oneMid, dif_neg hu, le_refl]
    a0 := LiveFees.installed_a0 S.B GD
    j0 := LiveFees.installed_j0 S.B GD
    launch := launch
    hL_pop := small }

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
variable
    (f : OwnerInputs (Member (ConcretePopulationSpec.F a Q input)
      (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; orderedData S.d (offerInputs input f) = S.d)

def winner_of_launch
    (L' : (S.winnerSpec f ordered).P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop)
    (launch : (∑ o, ∑ j, ∑ k, ind (alarm (S.winnerSpec f ordered) L' o j k)) ≤
      capacity (S.winnerSpec f ordered))
    (small : (∑ o, ∑ j, ∑ k, ind (L' o j k)) ≤
      ((Fintype.card ((S.winnerSpec f ordered).P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (Q - 6 : ℕ) * floorQ ^ 2)) :
    RemainingReaderHypotheses a Q input sel proj (S.winnerSpec f ordered) :=
  remaining_of_launch (S.winnerSpec f ordered) L'
    (winnerIssuedInput (proj := proj) S f ordered) launch small

#print axioms remaining_of_launch
#print axioms winner_of_launch
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
