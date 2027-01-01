import SignLogHT3WalkPair2752

/-!
The heap after an exhausted scan advances its join (docs/reduction/HT3FirstPassWalk2752.md).

* `Heap.after_advance` : `TopSeek.advance` writes STEP + 1 and CUR = 0 in the STEP/CUR doubleword
  of frame `j`. The heap invariant holds with `st j + 1` and `cur j = 0`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {r s t : MachineState} {c st : Nat → Nat} {cur : Nat → Word} {j : Nat}

theorem step_word (x : Nat) (small : x + 1 < 2^32) :
    ((BitVec.ofNat 64 x + 1).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zext32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : (1 : Word).toNat = 1 := rfl
  rw [this, Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := x + 1) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Heap.after_advance (heap : Heap r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (x13 : s.getReg .x13 = BitVec.ofNat 64 (st j))
    (small : st j + 1 < 2^32) (w : TopSeek.Write s t (TopSeek.incWord s)) :
    Heap r t c (Function.update st j (st j + 1)) (Function.update cur j 0) := by
  have sa := stateAddr_frame (s := s) ptr
  have keep (q : Word) (ne : q ≠ frame j + BitVec.ofNat 64 24) : t.getMem q = s.getMem q :=
    w.keep q (by rw [sa]; exact ne)
  have neq (k : Nat) (k2 : k < 824) (d : Nat) (hd : d < 64)
      (ne : k ≠ j ∨ d ≠ 24) : frame k + BitVec.ofNat 64 d ≠ frame j + BitVec.ofNat 64 24 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [frame_add_nat k2 d hd, frame_add_nat (by omega) 24 (by decide)] at this
    rcases ne with ne | ne <;> omega
  have k0 (k : Nat) (k2 : k < 824) : t.getMem (frame k) = s.getMem (frame k) := by
    have := keep (frame k + BitVec.ofNat 64 0) (neq k k2 0 (by decide) (.inr (by decide)))
    simpa using this
  refine ⟨?_, ?_, heap.bound, ?_, ?_, ?_⟩
  · intro k k1 k2; unfold listStart; rw [k0 k k2]; exact heap.start k k1 k2
  · intro k k1 k2; unfold listEnd; rw [k0 k k2]; exact heap.finish k k1 k2
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, word_lo t _ 24 rfl rfl, lo32, ← sa, w.stored, TopSeek.incWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_other _ _).2,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).1, x13]
      exact step_word _ small
    · rw [Function.update_of_ne hk, word_lo t _ 24 rfl rfl, lo32,
        keep _ (neq k (by omega) 24 (by decide) (.inl hk)), ← lo32, ← word_lo s _ 24 rfl rfl]
      exact heap.step k k1 k2
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, word_hi t _ 28 24 rfl rfl, hi32, ← sa, w.stored, TopSeek.incWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).2]
      rfl
    · rw [Function.update_of_ne hk, word_hi t _ 28 24 rfl rfl, hi32,
        keep _ (neq k (by omega) 24 (by decide) (.inl hk)), ← hi32, ← word_hi s _ 28 24 rfl rfl]
      exact heap.cursor k k1 k2
  · intro q nw
    have ne : q ≠ frame j + BitVec.ofNat 64 24 := by
      intro e; apply nw; refine .inr (.inl ⟨j, lo, by omega, .inr ?_⟩); rw [e]; rfl
    rw [keep q ne]; exact heap.outside q nw

#print axioms step_word
#print axioms Heap.after_advance

end Alias29.U2752.SignerLog.HT3Walk
