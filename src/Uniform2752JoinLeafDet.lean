import Uniform2752JoinInitialTip
import Uniform2752JoinLeafBuild

/-! The leaf triples as a function of seed, tree word and hash. Two
named inputs on the lower leaf builder: `LeafDet` (two runs with the
same seed, tree word and hash leave the same nine words at every leaf
frame's triple) and `LeafFlags` (the three top words of each triple
are 0 or 1). From these, one preparation describes every run. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open TopBatch (w small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
open TopHash (Span)
set_option autoImplicit false

variable {l : Layer} {j : Nat}

theorem triple_span (lo : count l/2 ≤ j) (hi : j < count l) : Span (tripleBase l j) 72 := by
  have r := triple_range lo hi
  have := layer_count l
  have := leaf_lt (t := layer l) (j := j) (by omega) (by omega)
  refine ⟨by omega,r.2.trans (by decide),?_⟩
  rw [tripleBase,small (by omega)]
  omega

#print axioms triple_span
end Alias29.U2752.JoinSweep

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.Digest (Place)
noncomputable section
set_option autoImplicit false

open scoped Classical

variable {seed : BitVec 128} {q : Hash} {p : Place} {l : Layer} {s u : MachineState}

/-- The tree index the lower call passes in x11, as a function of the place. -/
def treeWord (p : Place) (l : Layer) : Word :=
  Stores.packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
    (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val) >>> shift l

/-- The state at the lower call, with this seed at 24 and 16. -/
structure Seeded (seed : BitVec 128) (p : Place) (l : Layer) (s : MachineState) : Prop where
  key : s.getMem 24 ++ s.getMem 16 = seed
  tree : s.getReg .x11 = treeWord p l
  stack : s.getReg .x2 = 0x18d0

/-- The nine words of the triple at x. -/
def triple9 (x : Word) : List Word := [x,x+8,x+16,x+24,x+32,x+40,x+48,x+56,x+64]

/-- Named input (determinism). Two leaf runs entered with the same seed
and tree word under the same hash leave the same nine words at every
leaf frame's triple. -/
def LeafDet (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) : Prop :=
  ∀ s₁ u₁ s₂ u₂, Seeded seed p l s₁ → LeafLoaded l q s₁ u₁ → Seeded seed p l s₂ → LeafLoaded l q s₂ u₂ →
    ∀ j, LowerFrames.count l/2 ≤ j → j < LowerFrames.count l →
      ∀ a ∈ triple9 (JoinSweep.tripleBase l j), u₁.getMem a = u₂.getMem a

/-- Named input (shape). The words at offsets 16, 40 and 64 of every
leaf frame's triple are 0 or 1. -/
def LeafFlags (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) : Prop :=
  ∀ s u, Seeded seed p l s → LeafLoaded l q s u → ∀ j, LowerFrames.count l/2 ≤ j → j < LowerFrames.count l →
    ∀ a ∈ [JoinSweep.tripleBase l j + 16,JoinSweep.tripleBase l j + 40,
      JoinSweep.tripleBase l j + 64], (u.getMem a).toNat ≤ 1

/-- The second half of `LeafInputs`: every leaf frame's triple. -/
def Triples (l : Layer) (q : Hash) (u : MachineState) (f : Tree.Prepare) : Prop :=
  ∀ j, LowerFrames.count l/2 ≤ j → j < LowerFrames.count l →
    Tip.JoinTip.TripleAt u (JoinSweep.tripleBase l j) (Tip.JoinTip.firstBody f q j 0)

/-- One preparation describes the triples left by every leaf run
entered with this seed and tree word under this hash. -/
def LeafFunction (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) : Prop :=
  ∃ f : Tree.Prepare, ∀ s u, Seeded seed p l s → LeafLoaded l q s u → Triples l q u f

/-- The mask and six words of frame j's triple in u. -/
def bodyOf (u : MachineState) (l : Layer) (j : Nat) : Fin 8 × (Fin 6 → Uniform2752.JoinPackets.PacketWord) :=
  let x := JoinSweep.tripleBase l j
  (⟨((u.getMem (x+16)).toNat + 2*(u.getMem (x+40)).toNat + 4*(u.getMem (x+64)).toNat) % 8,
      Nat.mod_lt _ (by decide)⟩,
    ![u.getMem x,u.getMem (x+8),u.getMem (x+24),u.getMem (x+32),u.getMem (x+48),u.getMem (x+56)])

def canon (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) : Tree.Prepare :=
  if h : ∃ s u, Seeded seed p l s ∧ LeafLoaded l q s u then
    fun _ j => bodyOf (Classical.choose (Classical.choose_spec h)) l j
  else fun _ _ => (0,fun _ => 0)

theorem leafFunction (det : LeafDet seed q p l) (flags : LeafFlags seed q p l) :
    LeafFunction seed q p l := by
  refine ⟨canon seed q p l,fun s u entry out j lo hi => ?_⟩
  have h : ∃ s u, Seeded seed p l s ∧ LeafLoaded l q s u := ⟨s,u,entry,out⟩
  have spec := Classical.choose_spec (Classical.choose_spec h)
  have same := det s u _ _ entry out spec.1 spec.2 j lo hi
  have fl := flags s u entry out j lo hi
  have f16 := fl (JoinSweep.tripleBase l j + 16) (by simp)
  have f40 := fl (JoinSweep.tripleBase l j + 40) (by simp)
  have f64 := fl (JoinSweep.tripleBase l j + 64) (by simp)
  have e0 := same (JoinSweep.tripleBase l j) (by simp [triple9])
  have e8 := same (JoinSweep.tripleBase l j + 8) (by simp [triple9])
  have e16 := same (JoinSweep.tripleBase l j + 16) (by simp [triple9])
  have e24 := same (JoinSweep.tripleBase l j + 24) (by simp [triple9])
  have e32 := same (JoinSweep.tripleBase l j + 32) (by simp [triple9])
  have e40 := same (JoinSweep.tripleBase l j + 40) (by simp [triple9])
  have e48 := same (JoinSweep.tripleBase l j + 48) (by simp [triple9])
  have e56 := same (JoinSweep.tripleBase l j + 56) (by simp [triple9])
  have e64 := same (JoinSweep.tripleBase l j + 64) (by simp [triple9])
  unfold Tip.JoinTip.firstBody canon
  rw [dif_pos h]
  refine ⟨JoinSweep.triple_span lo hi,f16,f40,?_,e0,e8,e24,e32,e48,e56⟩
  show _ = ((_ + 2*_ + 4*_) % 8)
  rw [← e16,← e40,← e64]
  omega

#print axioms leafFunction
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
