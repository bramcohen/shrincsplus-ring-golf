import HT3LoopBatchLinks2752
import SignLogHT3WalkRecords2752

/-! See docs/reduction/SignLogHT3RecordLinks2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (Items read w small survivors)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def Links (s : MachineState) (j : Nat) : Prop :=
  ∀ p, InList s j p → ∀ b, b < 2 →
    InList s (2*j+b) (Signer.SaveTop.ptr (s.getMem (p+16)) b)

def ArrayIn (s : MachineState) (j d n : Nat) : Prop :=
  ∀ i < n, InList s j (w (read s (d+4*i)))

variable {s t : MachineState} {j d n k i : Nat} {g : Loop.Layout} {ys : Items}

theorem in_slot (a : listStart s j = g.a) (e : listEnd s j = g.a+32*n)
    (lt : k < n) : InList s j (w (g.a+32*k)) := by
  have hi : listEnd s j < 2^32 := (extractWord32 _ _).isLt
  exact ⟨k,by rw [a,bv_ofNat_toNat_of_lt (by omega)],by omega⟩

theorem slot_of_in {p : Word} (a : listStart s j = g.a) (e : listEnd s j = g.a+32*n)
    (h : InList s j p) : ∃ k < n, p = w (g.a+32*k) := by
  obtain ⟨k,hp,room⟩ := h
  refine ⟨k,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [a] at hp
  rw [← hp]
  simp [w]

private theorem pointer {x : Word} {b : Nat}
    (eq : extractWord32 x b = (w (read s d)).truncate 32) :
    Signer.SaveTop.ptr x b = w (read s d) := by
  have lt : read s d < 2^32 := (s.getWord32 _).isLt
  apply BitVec.eq_of_toNat_eq
  rw [Signer.SaveTop.ptr,eq]
  simp only [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,w,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : read s d < 2^64),Nat.mod_eq_of_lt lt]

theorem batch_links (path : Loop.LinkedPrefix g s t n ys)
    (a : listStart s j = g.a) (e : listEnd s j = g.a+32*g.r)
    (a' : listStart t j = g.a) (e' : listEnd t j = g.a+32*n)
    (old : Links s j) (left : ArrayIn s (2*j) g.l g.m)
    (right : ArrayIn s (2*j+1) g.q g.n)
    (keep : ∀ b < 2, ∀ p, InList s (2*j+b) p → InList t (2*j+b) p) :
    Links t j := by
  intro p hp b hb
  obtain ⟨k,lt,rfl⟩ := slot_of_in a' e' hp
  apply keep b hb
  change InList _ _ (Signer.SaveTop.ptr (t.getMem (Loop.linkWord g k)) b)
  rcases path.links k lt with ⟨prior,eq⟩|⟨⟨l,hl,x⟩,⟨r,hr,y⟩⟩
  · rw [eq]
    exact old _ (in_slot a e prior) b hb
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · rw [pointer x]
    exact left l hl
  · rw [pointer y]
    exact right r hr

private theorem output {zs : List Nat} (out : TopBatch.Output s d zs) (lt : i < zs.length) :
    read s (d+4*i) ∈ zs := by
  induction zs generalizing d i with
  | nil => simp at lt
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := out
    cases i with
    | zero => exact List.mem_cons.mpr (.inl head)
    | succ i =>
      rw [show d+4*(i+1) = d+4+4*i by omega]
      exact List.mem_cons.mpr (.inr (ih rest (by simpa using lt)))

private theorem kept {x : Nat} (mem : x ∈ survivors ys) : (x,0) ∈ ys := by
  induction ys with
  | nil => cases mem
  | cons item ys ih =>
    obtain ⟨p,f⟩ := item
    rw [survivors] at mem
    split at mem
    · rename_i eq
      subst f
      rcases List.mem_cons.mp mem with rfl|later
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)
    · exact List.mem_cons_of_mem _ (ih mem)

theorem batch_array (path : Loop.LinkedPrefix g s t n ys)
    (a : listStart t j = g.a) (e : listEnd t j = g.a+32*n)
    (out : TopBatch.Output t g.d (survivors ys)) :
    ArrayIn t j g.d (survivors ys).length := by
  intro z hz
  have mem := kept (output out hz)
  obtain ⟨k,lt,eq⟩ := path.located _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
  change read t (g.d+4*z) = g.a+32*k at eq
  rw [eq]
  exact in_slot a e lt

#print axioms batch_links
#print axioms batch_array
end Alias29.U2752.SignerLog.HT3Walk
