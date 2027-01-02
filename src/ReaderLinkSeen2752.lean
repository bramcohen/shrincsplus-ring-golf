import ReaderLinkInstalledWitness2752
import ReaderLinkHistory2752

/-! From a release history to first reads on the physical table. -/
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


variable (w : {w // S.B.usable w}) (i j : Half)

def exteriorCell (q : Query) :=
  letI := S.memberTab
  q ∈ hidden (domain a Q) (fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j)).2.1.val

def historyAgreement :=
  past (S.linkService w) (S.B.tree w) (S.B.labels w) (Q-6) =
    finalHistory (Q := Q) (a := a) (Y := S.B) S.exteriorService (w.val,i,j)

variable (agree : S.historyAgreement w i j)

include agree in
theorem seen_exterior {q : Query} (seen : S.linkSeen w i j q) (mem : S.exteriorCell w i j q) :
    ∃ k, S.exteriorRead w.val i j k q (S.linkHash w i j q) := by
  letI := S.memberTab
  unfold linkSeen at seen
  unfold historyAgreement at agree
  rw [agree] at seen
  exact from_history (Q := Q) (Y := S.B) S.readout S.exteriorService
    (w.val,i,j) q _ mem seen

include agree in
theorem seen_key_order (off : ¬ S.exteriorL w.val i j) (p : Startup.Node × Startup.Node)
    (x y z : BitVec 256) (eq : Pk.pkRootOf p z = drawKey S.B (w.val,i,j))
    (h₁ : S.linkSeen w i j (Pk.merge p)) (h₂ : S.linkSeen w i j (Pk.repeatQ 0 x))
    (h₃ : S.linkSeen w i j (Pk.repeatQ 1 y))
    (m₁ : S.exteriorCell w i j (Pk.merge p)) (m₂ : S.exteriorCell w i j (Pk.repeatQ 0 x))
    (m₃ : S.exteriorCell w i j (Pk.repeatQ 1 y))
    (e₁ : S.linkHash w i j (Pk.merge p) = x) (e₂ : S.linkHash w i j (Pk.repeatQ 0 x) = y)
    (e₃ : S.linkHash w i j (Pk.repeatQ 1 y) = z) :
    ∃ k l m, k < l ∧ l < m ∧ S.exteriorRead w.val i j k (Pk.merge p) x ∧
      S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y ∧
      S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z := by
  obtain ⟨k,r₁⟩ := S.seen_exterior w i j agree h₁ m₁
  obtain ⟨l,r₂⟩ := S.seen_exterior w i j agree h₂ m₂
  obtain ⟨m,r₃⟩ := S.seen_exterior w i j agree h₃ m₃
  rw [e₁] at r₁
  rw [e₂] at r₂
  rw [e₃] at r₃
  have ord := S.exterior_key_order w i j off k l m p x y z r₁ r₂ r₃ eq
  exact ⟨k,l,m,ord.1,ord.2,r₁,r₂,r₃⟩

#print axioms seen_exterior
#print axioms seen_key_order
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
