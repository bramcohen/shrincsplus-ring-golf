import ReaderLinkSignerSafe2752
import ReaderLinkInversePolicy2752
import ReaderLinkSigner2752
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
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.QueryFuel (signer_safe)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout.Exposure
  (noKey signer_only)

theorem internal_no_key {q : Query} (hit : S.internalAt w i j q) : noKey q := by
  by_contra bad
  obtain ⟨m,mem⟩ := signer_only (key i j) (extend (domain a Q) ∅ (S.B.lastTable w.val i j)) q bad hit
  exact bad (signer_safe (sk := key i j) (m := m) (h := S.finalHash w i j) mem)

theorem no_internal_key (p : Startup.Node × Startup.Node) (x y : BitVec 256) :
    ¬ S.internalKey w i j p x y := by
  rintro (⟨_,hit⟩ | ⟨_,hit⟩ | ⟨_,hit⟩)
  · exact (S.internal_no_key w i j hit).1 (classify_merge p)
  · exact (S.internal_no_key w i j hit).2.1 (classify_repeat x).1
  · exact (S.internal_no_key w i j hit).2.2 (classify_repeat y).2



theorem observed_inverse_key (ag : S.linkReplay w i j) (off : ¬ S.inverseL w.val i j)
    (p : Startup.Node × Startup.Node) (x y z : BitVec 256)
    (eq : Pk.pkRootOf p z = drawKey S.B (w.val,i,j))
    (h₁ : S.linkSeen w i j (Pk.merge p)) (h₂ : S.linkSeen w i j (Pk.repeatQ 0 x))
    (h₃ : S.linkSeen w i j (Pk.repeatQ 1 y))
    (e₁ : S.linkHash w i j (Pk.merge p) = x)
    (e₂ : S.linkHash w i j (Pk.repeatQ 0 x) = y)
    (e₃ : S.linkHash w i j (Pk.repeatQ 1 y) = z) :
    p = (S.inverseRecords w i j).pair ∨
    ∃ k l m, k < l ∧ l < m ∧ S.exteriorRead w.val i j k (Pk.merge p) x ∧
      S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y ∧
      S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z := by
  have bad := S.no_internal_key w i j p x y
  refine S.inverse_key w i j off p x y z eq ?_ ?_ ?_

  · by_cases same : Pk.merge p = Pk.merge (S.paidAt w i j).pair
    · exact .inl same
    have r := S.seen_stage w i j ag h₁ e₁ (by rw [classify_merge]; trivial)
      (fun h => bad (.inl ⟨same,h⟩))
    rcases r with a₁ | a₂ | a₃ | read
    · exact .inl a₁
    · have h := congrArg classifyQuery a₂
      rw [classify_merge,(classify_repeat _).1] at h
      contradiction
    · have h := congrArg classifyQuery a₃
      rw [classify_merge,(classify_repeat _).2] at h
      contradiction
    · exact .inr read
  · rw [(S.inverse_keys w i j).1]
    by_cases same : Pk.repeatQ 0 x = Pk.repeatQ 0 (S.paidAt w i j).keyA
    · exact .inl same
    have r := S.seen_stage w i j ag h₂ e₂ (by rw [(classify_repeat x).1]; trivial)
      (fun h => bad (.inr (.inl ⟨same,h⟩)))
    rcases r with a₁ | a₂ | a₃ | read
    · have h := congrArg classifyQuery a₁
      rw [(classify_repeat x).1,classify_merge] at h
      contradiction
    · exact .inl a₂
    · have h := congrArg classifyQuery a₃
      rw [(classify_repeat x).1,(classify_repeat _).2] at h
      contradiction
    · exact .inr read
  · rw [(S.inverse_keys w i j).2.1]
    by_cases same : Pk.repeatQ 1 y = Pk.repeatQ 1 (S.paidAt w i j).keyB
    · exact .inl same
    have r := S.seen_stage w i j ag h₃ e₃ (by rw [(classify_repeat y).2]; trivial)
      (fun h => bad (.inr (.inr ⟨same,h⟩)))
    rcases r with a₁ | a₂ | rest
    · have h := congrArg classifyQuery a₁
      rw [(classify_repeat y).2,classify_merge] at h
      contradiction
    · have h := congrArg classifyQuery a₂
      rw [(classify_repeat y).2,(classify_repeat _).1] at h
      contradiction
    · exact rest

#print axioms internal_no_key
#print axioms no_internal_key
#print axioms observed_inverse_key
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
