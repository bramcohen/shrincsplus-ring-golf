import ReaderLinkPartition2752
import ReaderLinkMixedInstalled2752

/-! Partition real observed key reads using the program footprint. -/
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

theorem seen_in_domain (ag : S.linkReplay w i j) {q : Query} (seen : S.linkSeen w i j q) :
    q ∈ domain a Q := by
  letI := S.memberTab
  let t := runTrial S.rows Q (sites a Q) S.back (trials a Q) (w.val,i,j)
  have onGrid : OnDraw t S.B w i j :=
    SignedRow.grid S.rows Q (sites a Q) S.back w i j (trials a Q) (bank a Q)
      (directScan S.d (bank a Q) Q (sites a Q) S.back w i j)
  have same : ∀ q ∈ domain a Q, S.linkHash w i j q = t.h q := by
    intro q mem
    rw [onGrid.hash,Draw.lastTable,dif_pos w.property]
    simp only [extend,dif_pos mem]
    rfl

  unfold linkReplay at ag
  unfold linkSeen at seen
  obtain ⟨m,k,es,rel,lt,atM,_⟩ := first_ask ag seen
  obtain ⟨walk,sub⟩ := scopeWalk t same onGrid.domain m
  rw [← walk,onGrid.seed,onGrid.service,onGrid.tree] at sub
  have eq : real programs (key i j) (S.linkHash w i j) (S.linkService w) (S.B.tree w) m =
      ((Raw.ask q k,es),rel) := (ag m lt.le).trans atM
  rw [eq] at sub
  change insert q (univ.biUnion fun v => rawScope (key i j) (k v)) ⊆ domain a Q at sub
  exact sub (mem_insert_self ..)

def internalAt (q : Query) :=
  internalCall (key i j) (extend (domain a Q) ∅ (S.B.lastTable w.val i j)) q

theorem seen_stage (ag : S.linkReplay w i j) {q : Query} {v : BitVec 256}
    (seen : S.linkSeen w i j q) (value : S.linkHash w i j q = v)
    (kind : treeKind (classifyQuery q)) (miss : ¬ S.internalAt w i j q) :
    q = Pk.merge (S.paidAt w i j).pair ∨ q = Pk.repeatQ 0 (S.paidAt w i j).keyA ∨
      q = Pk.repeatQ 1 (S.paidAt w i j).keyB ∨
      ∃ k, S.exteriorRead w.val i j k q v := by
  letI := S.memberTab
  have h := setup_partition (Q := Q) (Y := S.B) S.readout (w.val,i,j)
    (S.seen_in_domain w i j ag seen) kind miss
  dsimp only at h
  rw [S.paid_info w i j] at h
  rcases h with one | two | three | fresh
  · exact .inl one
  · exact .inr (.inl two)
  · exact .inr (.inr (.inl three))
  · rw [← value]
    exact .inr (.inr (.inr (S.replay_exterior w i j ag seen fresh)))


open _root_.Alias29.U2752.PacketClassifier (classify_merge classify_repeat)

def internalKey (p : Startup.Node × Startup.Node) (x y : BitVec 256) :=
  (Pk.merge p ≠ Pk.merge (S.paidAt w i j).pair ∧ S.internalAt w i j (Pk.merge p)) ∨
  (Pk.repeatQ 0 x ≠ Pk.repeatQ 0 (S.paidAt w i j).keyA ∧ S.internalAt w i j (Pk.repeatQ 0 x)) ∨
  (Pk.repeatQ 1 y ≠ Pk.repeatQ 1 (S.paidAt w i j).keyB ∧ S.internalAt w i j (Pk.repeatQ 1 y))

theorem key_partition (ag : S.linkReplay w i j) (off : ¬ S.exteriorL w.val i j)
    (p : Startup.Node × Startup.Node) (x y z : BitVec 256)
    (eq : Pk.pkRootOf p z = drawKey S.B (w.val,i,j))
    (h₁ : S.linkSeen w i j (Pk.merge p)) (h₂ : S.linkSeen w i j (Pk.repeatQ 0 x))
    (h₃ : S.linkSeen w i j (Pk.repeatQ 1 y))
    (e₁ : S.linkHash w i j (Pk.merge p) = x)
    (e₂ : S.linkHash w i j (Pk.repeatQ 0 x) = y)
    (e₃ : S.linkHash w i j (Pk.repeatQ 1 y) = z) :
    S.internalKey w i j p x y ∨ p = (S.paidAt w i j).pair ∨
    ∃ k l m, k < l ∧ l < m ∧ S.exteriorRead w.val i j k (Pk.merge p) x ∧
      S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y ∧
      S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z := by
  by_cases bad : S.internalKey w i j p x y
  · exact .inl bad
  refine .inr (S.mixed_key w i j off p x y z eq ?_ ?_ ?_)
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
  · by_cases same : Pk.repeatQ 0 x = Pk.repeatQ 0 (S.paidAt w i j).keyA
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
  · by_cases same : Pk.repeatQ 1 y = Pk.repeatQ 1 (S.paidAt w i j).keyB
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

#print axioms key_partition
#print axioms seen_in_domain
#print axioms seen_stage
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
