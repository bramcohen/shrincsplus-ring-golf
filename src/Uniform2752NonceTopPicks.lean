import SignLogHT3HeapStore2752

/-! See ReaderTopPicks2752 and ReaderUpperAcross2752 §6. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def atTree (s : MachineState) (j : ℕ) (p : Word) : Tree → Prop
  | .low v k n =>
    j = k ∧ 412 ≤ j ∧ j < 824 ∧
    s.getMem p = nodeLo0 v ∧ s.getMem (p+8) = nodeLo1 v ∧
    half s (p+16) 0 = n
  | .up v k a b =>
    j = k ∧ 2 ≤ j ∧ j < 412 ∧
    s.getMem p = nodeLo0 v ∧ s.getMem (p+8) = nodeLo1 v ∧
    atTree s (2*j) (Signer.SaveTop.ptr (s.getMem (p+16)) 0) a ∧
    atTree s (2*j+1) (Signer.SaveTop.ptr (s.getMem (p+16)) 1) b

def atPair (s : MachineState) (a : Tree × Tree) : Prop :=
  atTree s 2 (s.getReg .x17) a.1 ∧ atTree s 3 (s.getReg .x18) a.2

theorem tree_mem {s t : MachineState} {j : ℕ} {p : Word} {a : Tree}
    (mem : ∀ q, t.getMem q = s.getMem q) (h : atTree s j p a) : atTree t j p a := by
  induction a generalizing j p with
  | low v k n =>
    rw [atTree,half,mem,mem,mem]
    exact h
  | up v k a b l r =>
    rw [atTree,mem,mem,mem]
    rw [atTree] at h
    obtain ⟨eq,lo,hi,u,w,a',b'⟩ := h
    exact ⟨eq,lo,hi,u,w,l a',r b'⟩

theorem atPair.move {s t : MachineState} {a : Tree × Tree}
    (h : atPair s a) (mem : ∀ p, t.getMem p = s.getMem p)
    (left : t.getReg .x17 = s.getReg .x17)
    (right : t.getReg .x18 = s.getReg .x18) : atPair t a := by
  rw [atPair,left,right]
  exact ⟨tree_mem mem h.1,tree_mem mem h.2⟩

private theorem child_ptr {s : MachineState} {p x : Word} {k : Nat}
    (eq : half s p k = x.toNat) : Signer.SaveTop.ptr (s.getMem p) k = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Signer.SaveTop.ptr,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact eq

theorem atPick {s : MachineState} {S : Shape} {z : St} {i : ℕ}
    (wf : Wf S) (rep : Rep s S z) (ix : Indexed S z) (hi : i < z.es.length) :
    atTree s S.top (slotAt S.top i) (pick S z i) := by
  induction S generalizing z i with
  | tip j =>
    cases z with
    | join => exact False.elim rep
    | tip es =>
      change i < es.length at hi
      rw [Rep] at rep
      have a := rep.slots i hi
      simp only [pick,St.at',St.es,Shape.top,List.getD_eq_getElem _ _ hi,atTree]
      exact ⟨rfl,wf.1,wf.2,a.lo,a.hi,a.left⟩
  | join j L R il ir =>
    cases z with
    | tip => exact False.elim rep
    | join es l r u q =>
      change i < es.length at hi
      rw [Wf] at wf
      rw [Rep] at rep
      rw [Indexed] at ix
      obtain ⟨lo,up,tl,tr,wl,wr⟩ := wf
      obtain ⟨node,rl,rr,_⟩ := rep
      obtain ⟨_,xl,xr,bounds,_⟩ := ix
      have ok := bounds _ (List.getElem_mem hi)
      have a := node.slots i hi
      have left := il wl rl xl ok.1
      have right := ir wr rr xr ok.2.1
      rw [tl] at left
      rw [tr] at right
      simp only [pick,St.at',St.es,Shape.top,List.getD_eq_getElem _ _ hi,atTree]
      rw [child_ptr (x := slotAt (2*j) es[i].li) a.left,
        child_ptr (x := slotAt (2*j+1) es[i].ri) a.right]
      exact ⟨rfl,lo,up,a.lo,a.hi,left,right⟩

theorem atPickH {s : MachineState} {H : Heap} {j i f : ℕ}
    (store : Store s H) (links : Links H) (lo : 2 ≤ j) (hi : j < 824)
    (room : 412 ≤ j * 2^f) (valid : i < (H j).es.length) :
    atTree s j (slotAt j i) (pickH H f j i) := by
  induction f generalizing j i with
  | zero =>
    have tip : 412 ≤ j := by simpa using room
    obtain ⟨_,_,node⟩ := store j lo hi
    rw [if_pos tip] at node
    have a := node.slots i valid
    rw [pickH,atE,List.getD_eq_getElem _ _ valid,atTree]
    exact ⟨rfl,tip,hi,a.lo,a.hi,a.left⟩
  | succ f ih =>
    obtain ⟨_,_,node⟩ := store j lo hi
    rw [pickH]
    by_cases tip : 412 ≤ j
    · rw [if_pos tip] at node
      have a := node.slots i valid
      rw [if_pos tip,atE,List.getD_eq_getElem _ _ valid,atTree]
      exact ⟨rfl,tip,hi,a.lo,a.hi,a.left⟩
    · rw [if_neg tip] at node
      have a := node.slots i valid
      have ok := links j lo (by omega) _ (List.getElem_mem valid)
      have room' : 412 ≤ 2*j*2^f := by
        rw [pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2,← Nat.mul_assoc] at room
        exact room
      simp only [if_neg tip,List.getD_eq_getElem _ _ valid,atTree]
      rw [child_ptr (x := slotAt (2*j) (H j).es[i].li) a.left,
        child_ptr (x := slotAt (2*j+1) (H j).es[i].ri) a.right]
      exact ⟨rfl,lo,by omega,a.lo,a.hi,ih (by omega) (by omega) room' ok.1,
        ih (by omega) (by omega) (by rw [Nat.add_mul]; omega) ok.2⟩

#print axioms child_ptr
#print axioms tree_mem
#print axioms atPair.move
#print axioms atPick
#print axioms atPickH
end Alias29.U2752.Top.Mem.SignerHeap
