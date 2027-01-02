import OwnerTip2752

/-! Word-level effects and preserved memory after the menu return. -/

namespace Alias29.U2752.Signer.OwnerTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000

variable {s t : MachineState} {p : Word} {a f n i k : Nat}

theorem byte_bound (s : MachineState) : byte s ≤ 255 := by
  rw [byte, BitVec.toNat_and]
  exact Nat.and_le_right

private theorem read_congr {k : Nat} (e : t.mem = s.mem) : read t k = read s k := by
  simp only [read,getWord32_eq,MachineState.getMem,e]

theorem Done.last (d : Done s t p f a n) (r : Returned s p f a n) :
    read t (f+4) = a+32*n+32 := by
  have hi := r.room
  exact (read_congr d.mem).trans (read_same _ _ (by omega))

theorem Done.new (d : Done s t p f a n) (r : Returned s p f a n) :
    read t (a+32*n+24) = byte s ∧
    read t (a+32*n+28) = (if (lookup s a n).found.isSome then 1 else 0) := by
  have hi := r.room
  have al := r.records
  have fa := r.align
  have sep := r.apart
  have frame : Valid (f+4) := ⟨by omega,by omega⟩
  have tag : Valid (a+32*n+24) := ⟨by omega,by omega⟩
  have twin : Valid (a+32*n+28) := ⟨by omega,by omega⟩
  have hb := byte_bound s
  rw [read_congr (k := a+32*n+24) d.mem,read_congr (k := a+32*n+28) d.mem]
  unfold output
  dsimp only
  rw [read_other _ _ frame tag (by omega),read_other _ _ frame twin (by omega)]
  have first : read (label s (a+32*n)) (a+32*n+24) = byte s := by
    rw [label,read_other _ _ twin tag (by omega),read_same _ _ (by omega)]
  cases e : (lookup s a n).found with
  | none => exact ⟨first,read_same _ _ (by decide)⟩
  | some i =>
    obtain ⟨lo, stop, stride, _⟩ := search_found e
    have old : Valid (i+28) := ⟨by omega,by omega⟩
    refine ⟨?_,read_same _ _ (by decide)⟩
    rw [mark,read_other _ _ twin tag (by omega),read_other _ _ old tag (by omega),first]

theorem Done.matched (d : Done s t p f a n) (r : Returned s p f a n)
    (e : (lookup s a n).found = some i) :
    read t (i+28) = 1 ∧ Same s.mem i (s.getReg .x15) (s.getReg .x16) := by
  have hi := r.room
  have al := r.records
  have fa := r.align
  have sep := r.apart
  obtain ⟨lo, stop, stride, pair⟩ := search_found e
  have old : Valid (i+28) := ⟨by omega,by omega⟩
  have twin : Valid (a+32*n+28) := ⟨by omega,by omega⟩
  have frame : Valid (f+4) := ⟨by omega,by omega⟩
  refine ⟨?_,pair⟩
  rw [read_congr d.mem, output]
  rw [e,mark,read_other _ _ frame old (by omega),read_other _ _ twin old (by omega),
    read_same _ _ (by decide)]

/-- All other 32-bit fields, including START, LIMIT, the links, and the
labels in *every* earlier record, are unchanged. -/
theorem Done.words (d : Done s t p f a n) (r : Returned s p f a n)
    (ok : Valid k) (away : k ≠ f+4) (tag : k ≠ a+32*n+24) (twin : k ≠ a+32*n+28)
    (older : ∀ i, (lookup s a n).found = some i → k ≠ i+28) :
    read t k = read s k := by
  have hi := r.room
  have al := r.records
  have fa := r.align
  have sep := r.apart
  have v0 : Valid (f+4) := ⟨by omega,by omega⟩
  have v1 : Valid (a+32*n+24) := ⟨by omega,by omega⟩
  have v2 : Valid (a+32*n+28) := ⟨by omega,by omega⟩
  have old : read (label s (a+32*n)) k = read s k := by
    rw [label,read_other _ _ v2 ok (Ne.symm twin), read_other _ _ v1 ok (Ne.symm tag)]
  rw [read_congr d.mem, output]
  rw [read_other _ _ v0 ok (Ne.symm away)]
  cases e : (lookup s a n).found with
  | none => exact old
  | some i =>
    obtain ⟨lo, stop, stride, _⟩ := search_found e
    have v3 : Valid (i+28) := ⟨by omega,by omega⟩
    rw [mark,read_other _ _ v2 ok (Ne.symm twin),
      read_other _ _ v3 ok (Ne.symm (older i e)),old]

private theorem mem_store {b k : Nat} (s : MachineState) (v : Nat)
    (h : b%8 = 0) (width : k = 0 ∨ k = 4) (small' : b+8 ≤ 2^24) {z : Word}
    (away : z ≠ w b) : (store s (b+k) v).getMem z = s.getMem z := by
  apply MachineState.getMem_setMem_ne
  intro eq
  apply away
  rw [eq,← BitVec.toNat_inj,alignToDword_toNat,small (by omega),small (by omega)]
  omega

/-- Only three aligned 64-bit locations can change. On a miss, only
the frame and new record are written. -/
theorem Done.frame (d : Done s t p f a n) (r : Returned s p f a n)
    (z : Word) (away : z ≠ w f) (tag : z ≠ w (a+32*n+24))
    (older : ∀ i, (lookup s a n).found = some i → z ≠ w (i+24)) :
    t.getMem z = s.getMem z := by
  have hi := r.room
  have al := r.records
  have fa := r.align
  have sep := r.apart
  have clear (u : MachineState) (v : Nat) : (store u (a+32*n+28) v).getMem z = u.getMem z :=
    mem_store (k := 4) u v (by omega) (Or.inr rfl) (by omega) tag
  have old : (label s (a+32*n)).getMem z = s.getMem z :=
    (clear _ _).trans (mem_store (k := 0) s _ (by omega) (Or.inl rfl) (by omega) tag)
  have e : t.getMem z = (output s f a n).getMem z := congrFun d.mem z
  rw [e,output]
  rw [mem_store (k := 4) _ _ fa (Or.inr rfl) (by omega) away]
  cases found : (lookup s a n).found with
  | none => exact old
  | some i =>
    obtain ⟨lo, stop, stride, _⟩ := search_found found
    exact (clear _ _).trans ((mem_store (k := 4) _ _ (by omega)
      (Or.inr rfl) (by omega) (older i found)).trans old)

end Alias29.U2752.Signer.OwnerTip
