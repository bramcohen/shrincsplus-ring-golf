import SignLogCapOwnerDraw2752

/-! See docs/reduction/SignLogCapTree2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Stores.OwnerOffer (Entry)
open Attached.Route.HeadTrail (Opening)
open Lower (children)
open OwnerPath (chosen sibling top)
open PathWire (words owner ownerRow observed profile follow MenuLinks)
open LogCap.OwnerPass (Selection)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def payloadBound (s : MachineState) (x : Word) :=
  HT3.value (words s x).1 (words s x).2 < 131 * 2^120

inductive EntryTree (s : MachineState) : ℕ → Word → Prop where
  | leaf {x} (valid : Entry x) (small : payloadBound s x)
      (menu : MenuLinks (s.setReg .x17 x)) (data : Opening (s.setReg .x17 x)) :
      EntryTree s 0 x
  | join {x j} (valid : Entry x) (small : payloadBound s x)
      (left : EntryTree s j (children s x).1) (right : EntryTree s j (children s x).2) :
      EntryTree s (j+1) x

variable {s t : MachineState} {x : Word} {j r : ℕ} {k : Fin 4} {p : Place}

theorem EntryTree.basic (tree : EntryTree s j x) : Entry x ∧ payloadBound s x := by
  cases tree with
  | leaf valid small _ _ => exact ⟨valid,small⟩
  | join valid small _ _ => exact ⟨valid,small⟩

def Trees (s : MachineState) (j : ℕ) (v : Word × Word) :=
  EntryTree s j v.1 ∧ EntryTree s j v.2

theorem Trees.descent (roots : Trees s (top (Signer.Scan.PathWire.owner k)) (t.getReg .x17,t.getReg .x18))
    (mem : t.mem = s.mem) (hj : j ≤ top (Signer.Scan.PathWire.owner k)) :
    Trees s j (observed k r t j) := by
  have chain (i : ℕ) (hi : i ≤ top (Signer.Scan.PathWire.owner k)) :
      Trees s (top (Signer.Scan.PathWire.owner k)-i) (follow k r t i) := by
    induction i with
    | zero => exact roots
    | succ i ih =>
      have pair := ih (by omega)
      let q := top (Signer.Scan.PathWire.owner k) - i
      have eq : q = (top (Signer.Scan.PathWire.owner k)-(i+1))+1 := by unfold q; omega
      have sub (x : Word) (e : EntryTree s q x) :
          Trees s (top (Signer.Scan.PathWire.owner k)-(i+1)) (children t x) := by
        rw [eq] at e
        have same : children t x = children s x := by
          simp only [children,MachineState.getMem,mem]
        rw [same]
        cases e with
        | join _ _ left right => exact ⟨left,right⟩
      rw [follow]
      try dsimp only
      split
      · exact sub _ pair.1
      · exact sub _ pair.2
  have out := chain (top (Signer.Scan.PathWire.owner k)-j) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hj] at out
  exact out

theorem Trees.sides (roots : Trees s (top (Signer.Scan.PathWire.owner k)) (t.getReg .x17,t.getReg .x18))
    (mem : t.mem = s.mem) (hj : j ≤ top (Signer.Scan.PathWire.owner k)) :
    EntryTree s j (chosen r j (observed k r t)) ∧
    EntryTree s j (sibling r j (observed k r t)) := by
  have both := roots.descent (r := r) mem hj
  rw [chosen,sibling]
  split
  · exact both
  · exact And.symm both

theorem Trees.selection (a : BitVec 256)
    (roots : Trees s (top (Signer.Scan.PathWire.owner (profile p))) (t.getReg .x17,t.getReg .x18))
    (mem : t.mem = s.mem) : Selection p a t := by
  let k := profile p
  let r := ownerRow a k
  have last := (roots.sides (r := r) mem (Nat.zero_le _)).1
  cases last with
  | leaf valid _ menu data =>
    have fixed : Fixed (s.setReg .x17 (chosen r 0 (observed k r t)))
        (OwnerCodec.tip r (observed k r t) t) := fun q _ => congrFun mem q
    obtain ⟨kept,opening⟩ := fixed.opening rfl valid menu data
    refine ⟨?_,kept,?_,opening⟩
    · intro i hi
      have pair := roots.descent (r := r) mem hi.le
      exact ⟨pair.1.basic.1,pair.2.basic.1⟩
    · intro i _
      have small := (roots.sides (r := r) mem (Nat.sub_le _ i)).2.basic.2
      unfold payloadBound at small
      simp only [PathWire.ownerNode,words,MachineState.getMem,mem] at small ⊢
      exact small

theorem partners_of_trees {ps : List Word} (a : BitVec 256) (b : Bool)
    (current : EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) (source s))
    (others : ∀ q ∈ ps, EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) q) :
    Partners p a s b ps := by
  refine ⟨current.basic.1,fun q hq => (others q hq).basic.1,?_⟩
  intro q hq
  refine Trees.selection (s := s) a ?_ rfl
  change Trees s _ (ordered b q (source s))
  unfold ordered
  split
  · exact ⟨current,others q hq⟩
  · exact ⟨others q hq,current⟩

end Alias29.U2752.LogHeads.Bucket.Site
