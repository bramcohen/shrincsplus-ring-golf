import ReaderLinkReplay2752
import ReaderLinkMixed2752

/-! The mixed path theorem on the installed physical population. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PhysicalTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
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
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind Run)
open Short2755.Windows (floorQ)
open LinkReadout
open _root_.Alias29.Images
set_option synthInstance.maxSize 35000
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past)
open Exposure


theorem paid_info (w : {w // S.B.usable w}) (i j : Half) :
    letI := S.memberTab
    canonical (fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j)) =
      (S.paidAt w i j).info := by
  letI := S.memberTab
  rw [canonical_eq]
  exact link_info S.rows Q (sites a Q) S.back S.paidLeaf w i j (bank a Q)
    (directScan S.d (bank a Q) Q (sites a Q) S.back w i j)

theorem mixed_key (w : {w // S.B.usable w}) (i j : Half)
    (off : ¬ S.exteriorL w.val i j) (p : Startup.Node × Startup.Node)
    (x y z : BitVec 256) (eq : Pk.pkRootOf p z = drawKey S.B (w.val,i,j))
    (first : Pk.merge p = Pk.merge (S.paidAt w i j).pair ∨
      ∃ k, S.exteriorRead w.val i j k (Pk.merge p) x)
    (second : Pk.repeatQ 0 x = Pk.repeatQ 0 (S.paidAt w i j).keyA ∨
      ∃ l, S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y)
    (third : Pk.repeatQ 1 y = Pk.repeatQ 1 (S.paidAt w i j).keyB ∨
      ∃ m, S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z) :
    p = (S.paidAt w i j).pair ∨ ∃ k l m, k < l ∧ l < m ∧
      S.exteriorRead w.val i j k (Pk.merge p) x ∧
      S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y ∧
      S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z := by
  letI := S.memberTab
  exact mixed_order (Q := Q) (Y := S.B) S.readout S.exteriorService S.paidAt
    S.paid_draw_key S.paid_info w i j off p x y z eq first second third

#print axioms paid_info
#print axioms mixed_key
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
