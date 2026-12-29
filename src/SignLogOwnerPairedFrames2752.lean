import SignLogOwnerTreeStart2752
import SignLogOwnerInventory2752

/-! Both capped installations give the same frame starts and limits.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Heap (FitsRows PairedInventory headPtr)
open TopSeek (word)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

variable {h : Height} {s t u v : MachineState} {i j : ℕ}

theorem matched_node {cs : List ℕ} {a : Word}
    (l : Nodes cs i a s) (r : Nodes cs i a t) (fit : FitsRows cs i a h.count)
    (lo : i ≤ j) (hi : j < 2*h.count) :
    ∃ leaf p q z, Node j leaf p q z s ∧ Node j leaf p q z t := by
  induction cs generalizing i a with
  | nil => rw [FitsRows] at fit;omega
  | cons c cs ih =>
    rw [Nodes] at l r
    by_cases here : j < 2*i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact ⟨_,_,_,_,l.1 k (by omega),r.1 k (by omega)⟩
    · rw [FitsRows] at fit
      exact ih l.2 r.2 fit.2.2.2.2 (by omega)

structure Alike (j : ℕ) (s t : MachineState) : Prop where
  first : TopSeek.first t (framePtr j) = TopSeek.first s (framePtr j)
  limit : headPtr t j = headPtr s j
  zero : s.getMem (framePtr j+24) = 0
  other : t.getMem (framePtr j+24) = 0

theorem alike (l : Ready h s u) (r : Ready h t v) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    Alike j u v := by
  obtain ⟨x,lx,lu,_⟩ := l.allocated
  obtain ⟨y,ry,rv,_⟩ := r.allocated
  obtain ⟨_,_,_,_,first,second⟩ := matched_node (h := h) lx ry (fits h) lo hi
  have size := (Heap.width h).2
  have a := lu.node (by omega : j < 128) first
  have b := rv.node (by omega : j < 128) second
  refine ⟨?_,?_,a.step,b.step⟩
  · rw [TopSeek.first_eq,TopSeek.first_eq]
    exact congrArg (BitVec.zeroExtend 64) (b.start.trans a.start.symm)
  · exact congrArg (BitVec.zeroExtend 64) (b.limit.trans a.limit.symm)

theorem paired (l : Ready h s u) (r : Ready h t v) : PairedInventory h (fun _ => 0) u v := by
  have empty (x : Word) (used : PathWire.Occupied h (fun _ => 0) u x) : False := by
    obtain ⟨_,_,_,_,lt,_⟩ := used
    exact Nat.not_lt_zero _ lt
  exact ⟨l.inventory,r.inventory,fun _ lo hi => (alike l r lo hi).first,
    fun x used => (empty x used).elim,fun x used => (empty x used).elim⟩

theorem heads_zero (l : Ready h s u) (i : ℕ) (hi : i < 64) (j : ℕ) (hj : j = 2 ∨ j = 3) :
    u.getMem (LogHeads.slot (headPtr u j) i) = 0 := by
  obtain ⟨x,_,prior,out⟩ := l.allocated
  have keep : headPtr u j = headPtr x j := by
    unfold headPtr word
    rw [prior _ (by rcases hj with rfl|rfl <;> decide)]
  rw [keep]
  apply out.zero i hi
  rcases hj with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

#print axioms matched_node
#print axioms alike
#print axioms paired
#print axioms heads_zero
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
