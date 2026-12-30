import HT3Frames2752
import WordMem

/-! Read the frame initializer's stores through the same 32-bit loads
used by the HT3 traversal. The parent and child pointers name heap
indices, and the tip pointer names a leaf in path order. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 900000

variable {s t : MachineState} {j : Nat}

private theorem read32 (h : Heap 823 s t) (lo : 1 ≤ j) (hi : j < 824)
    (n : Nat) (hn : n < 64) :
    t.getWord32 (addr j + w n) =
      extractWord32 (field j (w (n/8*8)) (s.getMem (addr j + w (n/8*8)))) (n%8/4) := by
  have loc (k : Nat) (hk : k < 64) : (addr j + w k).toNat = base j + k := by
    rw [BitVec.toNat_add,addr_nat (by omega),bv_ofNat_toNat_of_lt (by omega)]
    unfold base
    omega
  have half : byteOffset (addr j + w n) = n%8 := by
    rw [byteOffset_eq,loc n hn]
    unfold base
    omega
  have al : alignToDword (addr j + w n) = addr j + w (n/8*8) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,loc n hn,loc _ (by omega)]
    unfold base
    omega
  rw [getWord32_eq, al, half, h.fieldAt _ lo (by omega) _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]

private theorem getLow (old x : Word) : extractWord32 (low old x) 0 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).1

private theorem getHigh (old x : Word) : extractWord32 (high old x) 1 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).2

private theorem lowHigh (old lo hi : Word) :
    extractWord32 (high (low old lo) hi) 0 = lo.truncate 32 :=
  (extractWord32_replaceWord32_other (low old lo) _).2.trans (getLow _ _)

private theorem highLow (old hi lo : Word) :
    extractWord32 (low (high old hi) lo) 1 = hi.truncate 32 :=
  (extractWord32_replaceWord32_other (high old hi) _).1.trans (getHigh _ _)

def leafNo (j : Nat) := if j < 512 then j-100 else j-512

private theorem pointers : ∀ i : Fin 824,
    let j := i.val
    ((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000 = addr (j/2) ∧
    (w j <<< (7 : Nat)) + 0x92000 = addr (2*j) ∧
    (412 ≤ j → 72 * leaf j (origin j) + 0x80000 = w (0x80000 + 72*leafNo j)) := by
  -- HT3FrameAddresses2752.md
  intro i
  let j := i.val
  have hi : j < 824 := i.isLt
  have nat : (w j).toNat = j := by rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  dsimp only
  change ((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000 = addr (j/2) ∧
    (w j <<< (7 : Nat)) + 0x92000 = addr (2*j) ∧
    (412 ≤ j → 72 * leaf j (origin j) + 0x80000 = w (0x80000 + 72*leafNo j))
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,nat,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,w,BitVec.toNat_ofNat,
      show (0x92000 : Word).toNat = 0x92000 from rfl]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,nat,Nat.shiftLeft_eq,addr,w,
      BitVec.toNat_ofNat,show (0x92000 : Word).toNat = 0x92000 from rfl]
    omega
  · intro lo
    have index : (leaf j (origin j)).toNat = leafNo j := by
      unfold leaf leafNo
      split
      · rw [BitVec.toNat_add,nat,show (-100#64).toNat = 2^64 - 100 from rfl]
        omega
      · have log : j.log2 = 9 := (Nat.log2_eq_iff (by omega)).2 (by constructor <;> omega)
        rw [BitVec.toNat_sub,nat,origin,log,show (w (2^9)).toNat = 512 from rfl]
        omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_mul,index,w,BitVec.toNat_ofNat,
      show (72 : Word).toNat = 72 from rfl,show (0x80000 : Word).toNat = 0x80000 from rfl,
      Nat.mod_add_mod,Nat.add_comm]

#print axioms pointers

structure Fields (j : Nat) (t : MachineState) : Prop where
  start : t.getWord32 (addr j + 0) = (lists j).truncate 32
  finish : t.getWord32 (addr j + 4) = (lists j).truncate 32
  limit : t.getWord32 (addr j + 8) = (Frames.limit j (lists j)).truncate 32
  modulus : t.getWord32 (addr j + 12) = (w (Frames.modulus j)).truncate 32
  left : t.getWord32 (addr j + 16) = (if j < 412 then addr (2*j) else 0).truncate 32
  parent : t.getWord32 (addr j + 20) = (addr (j/2)).truncate 32
  step : t.getWord32 (addr j + 24) = 0
  cur : t.getWord32 (addr j + 28) = 0
  header : t.getMem (addr j + 32) = Frames.header j (origin j) (level j)
  triple : 412 ≤ j → t.getWord32 (addr j + 40) = (w (0x80000 + 72*leafNo j)).truncate 32
  out : t.getWord32 (addr j + 48) = (output j (lists j)).truncate 32
  used : t.getWord32 (addr j + 52) = (output j (lists j)).truncate 32
  stop : t.getWord32 (addr j + 56) = (Frames.stop j (lists j)).truncate 32

theorem Heap.readback (h : Heap 823 s t) (j : Nat) (lo : 1 ≤ j) (hi : j < 824) :
    Fields j t := by
  have rd := read32 h lo hi
  have spec : ((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000 = addr (j/2) ∧
      (w j <<< (7 : Nat)) + 0x92000 = addr (2*j) ∧
      (412 ≤ j → 72 * leaf j (origin j) + 0x80000 = w (0x80000 + 72*leafNo j)) :=
    pointers ⟨j,hi⟩
  constructor
  · rw (config := { transparency := .default }) [rd 0 (by decide)]
    simp [field,word,links,common,w,lowHigh]
  · rw (config := { transparency := .default }) [rd 4 (by decide)]
    simp [field,word,links,common,w,getHigh]
  · rw (config := { transparency := .default }) [rd 8 (by decide)]
    simp [field,word,links,common,w,lowHigh]
  · rw (config := { transparency := .default }) [rd 12 (by decide)]
    simp [field,word,links,common,w,getHigh]
  · rw (config := { transparency := .default }) [rd 16 (by decide)]
    by_cases inner : j < 412 <;> simp [field,word,links,w,getLow,inner]
    exact congrArg (BitVec.setWidth 32) spec.2.1
  · rw (config := { transparency := .default }) [rd 20 (by decide)]
    by_cases inner : j < 412 <;> simp [field,word,links,common,w,highLow,inner] <;>
      exact congrArg (BitVec.setWidth 32) spec.1
  · rw (config := { transparency := .default }) [rd 24 (by decide)]
    simp [field,word,links,common,w]
    rfl
  · rw (config := { transparency := .default }) [rd 28 (by decide)]
    simp [field,word,links,common,w]
    rfl
  · rw [h.fieldAt _ lo (by omega) _ (by decide)]
    rfl
  · intro tip
    rw (config := { transparency := .default }) [rd 40 (by decide)]
    simp [field,word,links,w,getLow,if_neg (Nat.not_lt.mpr tip)]
    simpa [w] using congrArg (BitVec.setWidth 32) (spec.2.2 tip)
  · rw (config := { transparency := .default }) [rd 48 (by decide)]
    simp [field,word,links,common,w,lowHigh]
  · rw (config := { transparency := .default }) [rd 52 (by decide)]
    simp [field,word,links,common,w,getHigh]
  · rw (config := { transparency := .default }) [rd 56 (by decide)]
    simp [field,word,links,common,w,getLow]

#print axioms Heap.readback
end Alias29.U2752.HT3.Frames
