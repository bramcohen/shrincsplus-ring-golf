import SignLogHT3WalkPair2752

namespace Alias29.U2752.SignerLog.HT3Walk
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {r s t : MachineState} {c st : Nat → Nat} {cur : Nat → Word} {j f : Nat}

theorem step_word (x : Nat) (small : x + 1 < 2^32) :
    ((BitVec.ofNat 64 x + 1).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zext32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := x + 1) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem HeapUpTo.after_advance (heap : HeapUpTo f r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (x13 : s.getReg .x13 = BitVec.ofNat 64 (st j))
    (small : st j + 1 < 2^32) (w : TopSeek.Write s t (TopSeek.incWord s)) :
    HeapUpTo f r t c (Function.update st j (st j + 1)) (Function.update cur j 0) :=
  heap.after_state_write ptr lo hj w
    (fun k _ => ⟨fun hk => by
      subst hk
      rw [Function.update_self, TopSeek.incWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_other _ _).2,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).1, x13]
      exact step_word _ small,
      fun hk => Function.update_of_ne hk _ _⟩)
    (fun k _ => ⟨fun hk => by
      subst hk
      rw [Function.update_self, TopSeek.incWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).2]; rfl,
      fun hk => Function.update_of_ne hk _ _⟩)

theorem Heap.after_advance (heap : Heap r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (x13 : s.getReg .x13 = BitVec.ofNat 64 (st j))
    (small : st j + 1 < 2^32) (w : TopSeek.Write s t (TopSeek.incWord s)) :
    Heap r t c (Function.update st j (st j + 1)) (Function.update cur j 0) :=
  (heap.toUpTo.after_advance ptr lo hj x13 small w).toHeap

#print axioms Heap.after_advance
end Alias29.U2752.SignerLog.HT3Walk
