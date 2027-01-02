import ReaderCountPayment2752

/-! ReaderOuterCount2752.md, two linear comparisons on the actual
winner population. Apply the unusable census before taking bounds. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment
open Finset
open Short2755.Windows (floorQ)
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 2000
variable {Ω : Type} [Fintype Ω]

theorem correction_count (Us : Ω → Prop) :
    (∑ ω, correction Us ω) =
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) *
        (Fintype.card {ω : Ω // ¬ Us ω} : ℚ) := by
  unfold correction
  rw [← mul_sum, Fintype.card_subtype, card_filter, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  unfold ind
  split_ifs <;> simp

theorem union_count (P U : Ω → Fin (2^128) → Fin (2^128) → Prop) :
    (∑ ω, ∑ j, ∑ k, ind (P ω j k)) +
      (∑ ω, ∑ j, ∑ k, ind (U ω j k ∧ ¬ P ω j k)) =
      ∑ ω, ∑ j, ∑ k, ind (P ω j k ∨ U ω j k) := by
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : P ω j k <;> simp [ind, h]

#print axioms correction_count
#print axioms union_count
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment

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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment
  (charges credit correction_count union_count two_bounds)

def hitCost : ℚ :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  charges (LiveFees.installedJx S.B GD) (LiveFees.installedD0 S.B GD)
    (oneMid S) (LiveFees.installedA S.B GD)

def paidCredit : ℚ :=
  base (S.P.space (Q - 6)) + total (fullPayment S) +
    floorQ * (3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) *
      (ReaderCharge.lostMass (ConcretePopulationSpec.F a Q input)
        (ConcretePopulationSpec.tg a Q input sel).T * Fintype.card (S.P.space (Q - 6))))

def forcedBound : Prop :=
  hitCost S + (∑ o, ∑ j, ∑ k, ind (forced S o j k)) ≤ paidCredit S

def jointBound : Prop :=
  hitCost S + (∑ o, ∑ j, ∑ k, ind (forced S o j k ∨ missed S o j k)) ≤
    paidCredit S + ((6 * (Q - 6) * Fintype.card (S.P.space (Q - 6)) : ℕ) : ℚ)

/-- The second count is a union, so an uncovered forced trial costs only once. -/
theorem count_iff :
    required S ≤ capacity S ↔ forcedBound S ∧ jointBound S := by
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  have e := two_bounds S.B.usable (LiveFees.installedJx S.B GD)
    (LiveFees.installedD0 S.B GD) (oneMid S) (LiveFees.installedA S.B GD) (fullPayment S)
    (∑ o, ∑ j, ∑ k, ind (forced S o j k))
    (∑ o, ∑ j, ∑ k, ind (missed S o j k ∧ ¬ forced S o j k))
    ((6 * (Q - 6) * Fintype.card (S.P.space (Q - 6)) : ℕ) : ℚ)
  rw [add_assoc (charges _ _ _ _) (∑ o, ∑ j, ∑ k, ind (forced S o j k)),
    union_count (forced S) (missed S), credit, correction_count, S.count] at e
  exact e

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
variable
    (f : OwnerInputs (Member (ConcretePopulationSpec.F a Q input)
      (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; orderedData S.d (offerInputs input f) = S.d)

def winner_of_bounds
    (forced_ok : forcedBound (S.winnerSpec f ordered))
    (joint_ok : jointBound (S.winnerSpec f ordered)) :
    RemainingReaderHypotheses a Q input sel proj (S.winnerSpec f ordered) :=
  winner_of_count S f ordered ((count_iff _).mpr ⟨forced_ok, joint_ok⟩)

#print axioms count_iff
#print axioms winner_of_bounds
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
