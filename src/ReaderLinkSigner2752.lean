import ReaderLinkTop2752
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

def signerAt (q : Query) :=
  ∃ m, q ∈ queryList (extend (domain a Q) ∅ (S.B.lastTable w.val i j))
    (programs .sign (key i j,m))

def signerKey (p : Startup.Node × Startup.Node) (x y : BitVec 256) :=
  (Pk.merge p ≠ Pk.merge (S.paidAt w i j).pair ∧ S.signerAt w i j (Pk.merge p)) ∨
  (Pk.repeatQ 0 x ≠ Pk.repeatQ 0 (S.paidAt w i j).keyA ∧ S.signerAt w i j (Pk.repeatQ 0 x)) ∨
  (Pk.repeatQ 1 y ≠ Pk.repeatQ 1 (S.paidAt w i j).keyB ∧ S.signerAt w i j (Pk.repeatQ 1 y))

theorem signer_partition (ag : S.linkReplay w i j) (off : ¬ S.exteriorL w.val i j)
    (p : Startup.Node × Startup.Node) (x y z : BitVec 256)
    (eq : Pk.pkRootOf p z = drawKey S.B (w.val,i,j))
    (h₁ : S.linkSeen w i j (Pk.merge p)) (h₂ : S.linkSeen w i j (Pk.repeatQ 0 x))
    (h₃ : S.linkSeen w i j (Pk.repeatQ 1 y))
    (e₁ : S.linkHash w i j (Pk.merge p) = x)
    (e₂ : S.linkHash w i j (Pk.repeatQ 0 x) = y)
    (e₃ : S.linkHash w i j (Pk.repeatQ 1 y) = z) :
    S.signerKey w i j p x y ∨ p = (S.paidAt w i j).pair ∨
    ∃ k l m, k < l ∧ l < m ∧ S.exteriorRead w.val i j k (Pk.merge p) x ∧
      S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y ∧
      S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z := by

  rcases S.key_partition w i j ag off p x y z eq h₁ h₂ h₃ e₁ e₂ e₃ with inside | rest
  · left
    rcases inside with ⟨ne,hit⟩ | ⟨ne,hit⟩ | ⟨ne,hit⟩
    · exact .inl ⟨ne,signer_only _ _ (Pk.merge p) (fun h => h.1 (classify_merge p)) hit⟩
    · exact .inr (.inl ⟨ne,signer_only _ _ (Pk.repeatQ 0 x)
        (fun h => h.2.1 (classify_repeat x).1) hit⟩)
    · exact .inr (.inr ⟨ne,signer_only _ _ (Pk.repeatQ 1 y)
        (fun h => h.2.2 (classify_repeat y).2) hit⟩)
  · exact .inr rest

#print axioms signer_partition
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
