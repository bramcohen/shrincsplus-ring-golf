import ReaderLinkObserved2752
import ReaderLinkWitnessOrder2752

/-! Installed first reads on the same physical draw. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open Short2755.Windows (floorQ)
open LinkReadout
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752 (LeafAnswer)
open _root_.Alias29.Images
set_option synthInstance.maxSize 35000



open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Run gridServiceP Nfree N0 N1 key)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past first_ask)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752 (images2752)


open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Exposure

def exteriorService (w : S.P.space (Q-6)) :=
  if h : S.B.usable w then S.linkService ⟨w,h⟩ else silent

def exteriorL (w : S.P.space (Q-6)) (i j : Half) :=
  letI := S.memberTab
  shared (Q := Q) (Y := S.B) S.readout S.exteriorService S.paidAt (w,i,j)

def exteriorRead (w : S.P.space (Q-6)) (i j : Half) :=
  letI := S.memberTab
  wholeRead (Q := Q) (Y := S.B) S.readout S.exteriorService (w,i,j)

theorem exteriorL_pop (hi : Q-2 ≤ 2^127) :
    (∑ w, ∑ i, ∑ j, ind (S.exteriorL w i j)) ≤
      ((Fintype.card (S.P.space (Q-6)) : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  letI := S.memberTab
  exact shared_population (Q := Q) (Y := S.B) S.readout S.exteriorService
    S.paidAt (by omega)

theorem exteriorL_off (w : S.P.space (Q-6)) (i j : Half) (off : ¬ S.B.usable w) :
    ¬ S.exteriorL w i j := fun h => off h.1

theorem exterior_key_order (w : {w // S.B.usable w}) (i j : Half)
    (off : ¬ S.exteriorL w.val i j) (k l m : Fin (Q-6))
    (p : Startup.Node × Startup.Node) (x y z : BitVec 256)
    (first : S.exteriorRead w.val i j k (Pk.merge p) x)
    (second : S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y)
    (third : S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z)
    (eq : Pk.pkRootOf p z = drawKey S.B (w.val,i,j)) :
    k < l ∧ l < m := by
  letI := S.memberTab
  exact triple_order (Q := Q) (Y := S.B) S.readout S.exteriorService S.paidAt
    w i j off S.paid_draw_key k l m p x y z first second third eq

#print axioms exteriorL_pop
#print axioms exteriorL_off
#print axioms exterior_key_order
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
