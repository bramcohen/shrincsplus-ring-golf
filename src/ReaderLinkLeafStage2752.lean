import ReaderLinkLeafTransfer2752
import ReaderLinkSigner2752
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

variable (w : {w // S.B.usable w}) (i j : Half)


open _root_.Alias29.Contest (extend)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (OnDraw scopeWalk)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (first_ask)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (rawScope)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)

open _root_.Alias29.U2752.PacketClassifier (classify_merge classify_repeat)


open _root_.Uniform2752.Reader.Program (queryList)


open _root_.Alias29.U2752.Verifier.Leaf (Packet)


theorem lower_stage (ag : S.linkReplay w i j) {q : Query} {v : BitVec 256}
    (seen : S.linkSeen w i j q) (value : S.linkHash w i j q = v)
    {l t d : ℕ} (hl : l < 3)
    (shape : classifyQuery q = .htLeafFirst l t d ∨ classifyQuery q = .htLeafAgain l t d) :
    S.signerAt w i j q ∨ ∃ k, S.exteriorRead w.val i j k q v := by
  by_cases inside : S.internalAt w i j q
  · left
    rcases inside with signer | top
    · exact signer
    have lower := (safe_on_list _ _ (top_safe (key i j)) q top).2 l t d hl
    exact (shape.elim lower.1 lower.2).elim
  have tree : treeKind (classifyQuery q) := by
    rcases shape with h | h <;> rw [h] <;> trivial
  right
  rcases S.seen_stage w i j ag seen value tree inside with h | h | h | read
  · rw [h,classify_merge] at shape
    rcases shape with e | e <;> cases e
  · rw [h,(classify_repeat _).1] at shape
    rcases shape with e | e <;> cases e
  · rw [h,(classify_repeat _).2] at shape
    rcases shape with e | e <;> cases e
  · exact read

theorem lower_order (ag : S.linkReplay w i j) (off : ¬ S.exteriorL w.val i j)
    (p : Packet) (x y : BitVec 256) (hl : p.layer.val < 3)
    (width : _root_.Alias29.U2752.LeafAnswer.width p.layer = 119)
    (seen₁ : S.linkSeen w i j p.query) (ans₁ : S.linkHash w i j p.query = x)
    (seen₂ : S.linkSeen w i j (p.repeatQuery x)) (ans₂ : S.linkHash w i j (p.repeatQuery x) = y)
    (node : (S.paidAt w i j).node p.layer.val p.tree.toNat (p.leaf % 4096) =
      some (_root_.Alias29.U2752.LeafAnswer.node p.layer y))
    (first : S.signerAt w i j p.query →
      (S.paidAt w i j).slot p = some p.query ∧ x = (S.paidAt w i j).W p.query)
    (second : S.signerAt w i j (p.repeatQuery x) →
      ∃ q, (S.paidAt w i j).slot p = some q ∧
        step q ((S.paidAt w i j).W q) = some (p.repeatQuery x))
    (transfer : ∀ R, candidate (Q := Q) (Y := S.B) S.readout S.paidAt
      (fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j)) R →
      (∀ k, S.exteriorRead w.val i j k p.query x →
        (S.paidAt w i j).prescribed p.query = some x.toFin →
        R.prescribed p.query = some x.toFin) ∧
      (∀ k m, S.exteriorRead w.val i j k p.query x →
        S.exteriorRead w.val i j m (p.repeatQuery x) y → ¬ k < m →
        ∀ b, (S.paidAt w i j).node p.layer.val p.tree.toNat (p.leaf % 4096) = some b →
          R.node p.layer.val p.tree.toNat (p.leaf % 4096) = some b)) :
    ((S.paidAt w i j).slot p = some p.query ∧ x = (S.paidAt w i j).W p.query) ∨
      ∃ k m, k < m ∧ S.exteriorRead w.val i j k p.query x ∧
        S.exteriorRead w.val i j m (p.repeatQuery x) y := by
  letI := S.memberTab
  obtain ⟨R,mem,clear⟩ := clear_candidate (Q := Q) (Y := S.B) S.readout S.exteriorService
    S.paidAt w i j off
  obtain ⟨single,double⟩ := transfer R mem
  exact leaf_transfer (S.paidAt w i j) R clear p x y width node
    ((S.lower_stage w i j ag seen₁ ans₁ hl (.inl (leaf_input p).1)).imp_left first)
    ((S.lower_stage w i j ag seen₂ ans₂ hl (.inr (leaf_repeat p x).1)).imp_left second)
    single double

#print axioms lower_stage
#print axioms lower_order
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
