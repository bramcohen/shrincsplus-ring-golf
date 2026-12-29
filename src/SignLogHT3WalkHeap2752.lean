import SignLogHT3WalkTip2752
import SignLogHT3WalkDescend2752
import SignLogHT3WalkPotential2752

/-!
The heap layer of the HT3 first pass (docs/reduction/HT3FirstPassWalk2752.md).

* `Written r q` : the doublewords the first pass may change: the hash ports, the START/END and
  STEP/CUR doublewords of each frame, and the list areas (from the reference `r`).
* `Shape r M` : the static layout at the reference state `r` (lists above the frames, ordered and
  below `0xff6000`, LIMIT, LEFT, PARENT, label modulus `M j`, and the tip node triples).
* `Heap r s c st cur` : the frame fields of `s` in terms of counts `c`, STEPs `st` and cursors
  `cur`, with every unwritten doubleword equal to `r`.
* `Heap.static` : the static doublewords of each frame keep their reference values.
* `Heap.tip_inputs` : at a tip frame with room, every hypothesis of `tip_event` holds, with
  `n = c j` and modulus `M (j/2)`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel

variable {r s : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word} {j : Nat}

def lo32 (s : MachineState) (q : Word) : Word := (extractWord32 (s.getMem q) 0).zeroExtend 64
def hi32 (s : MachineState) (q : Word) : Word := (extractWord32 (s.getMem q) 1).zeroExtend 64

theorem word_lo (s : MachineState) (p : Word) (k : Nat)
    (hd : alignToDword (BitVec.ofNat 64 k) = BitVec.ofNat 64 k)
    (hb : byteOffset (BitVec.ofNat 64 k) / 4 = 0) :
    TopSeek.word s p k = lo32 s (p + BitVec.ofNat 64 k) := by
  unfold TopSeek.word lo32; rw [hd, hb]

theorem word_hi (s : MachineState) (p : Word) (k d : Nat)
    (hd : alignToDword (BitVec.ofNat 64 k) = BitVec.ofNat 64 d)
    (hb : byteOffset (BitVec.ofNat 64 k) / 4 = 1) :
    TopSeek.word s p k = hi32 s (p + BitVec.ofNat 64 d) := by
  unfold TopSeek.word hi32; rw [hd, hb]

def portArea (q : Word) : Prop := 0x2000 ≤ q.toNat ∧ q.toNat < 0x2060

def listArea (r : MachineState) (j : Nat) (q : Word) : Prop :=
  listStart r j ≤ q.toNat ∧ q.toNat < listStart r j + 32 * cap j

def Written (r : MachineState) (q : Word) : Prop :=
  portArea q ∨ (∃ j, 1 ≤ j ∧ j < 824 ∧ (q = frame j ∨ q = frame j + 24)) ∨
    ∃ j, 2 ≤ j ∧ j < 824 ∧ listArea r j q

structure Shape (r : MachineState) (M : Nat → Nat) : Prop where
  listLo : ∀ j, 2 ≤ j → j < 824 → 0x9ee00 ≤ listStart r j
  listAlign : ∀ j, 2 ≤ j → j < 824 → listStart r j % 32 = 0
  listTop : ∀ j, 2 ≤ j → j < 824 → listStart r j + 32 * cap j ≤ 0xff6000
  apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart r j + 32 * cap j ≤ listStart r k
  limit : ∀ j, 2 ≤ j → j < 824 → (lo32 r (frame j + 8)).toNat = listStart r j + 32 * cap j
  left : ∀ j, 1 ≤ j → j < 824 → lo32 r (frame j + 16) = if j < 412 then frame (2*j) else 0
  parent : ∀ j, 2 ≤ j → j < 824 → hi32 r (frame j + 16) = frame (j/2)
  modulus : ∀ j, 1 ≤ j → j < 412 → Fits (M j) ∧ hi32 r (frame j + 8) = divisor (M j)
  nodes : ∀ j, 412 ≤ j → j < 824 → TopHash.Span (lo32 r (frame j + 40)) 72

structure Heap (r s : MachineState) (c st : Nat → Nat) (cur : Nat → Word) : Prop where
  start : ∀ j, 1 ≤ j → j < 824 → listStart s j = listStart r j
  finish : ∀ j, 2 ≤ j → j < 824 → listEnd s j = listStart r j + 32 * c j
  bound : ∀ j, 2 ≤ j → j < 824 → c j ≤ cap j
  step : ∀ j, 1 ≤ j → j < 412 → TopSeek.word s (frame j) 24 = BitVec.ofNat 64 (st j)
  cursor : ∀ j, 1 ≤ j → j < 412 → TopSeek.word s (frame j) 28 = cur j
  outside : ∀ q, ¬ Written r q → s.getMem q = r.getMem q

theorem frame_lt (hj : j < 824) : (frame j).toNat < 0x9ee00 := by
  rw [frame_nat (by omega)]; omega

theorem frame_add_nat (hj : j < 824) (d : Nat) (hd : d < 64) :
    (frame j + BitVec.ofNat 64 d).toNat = 0x92000 + 64*j + d := by
  rw [BitVec.toNat_add, frame_nat (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d < 2^64 by omega),
    Nat.mod_eq_of_lt (show 0x92000 + 64*j + d < 2^64 by omega)]

/-- A frame doubleword at offset `d ∈ {8, 16, 32, 40, 48, 56}` is never written. -/
theorem static_unwritten (shape : Shape r M) (lo : 1 ≤ j) (hj : j < 824) (d : Nat)
    (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :
    ¬ Written r (frame j + BitVec.ofNat 64 d) := by
  have e := frame_add_nat hj d hd
  rintro (port | ⟨k, k1, k2, eq | eq⟩ | ⟨k, k1, k2, a, b⟩)
  · unfold portArea at port; omega
  · have := congrArg BitVec.toNat eq; rw [e, frame_nat (by omega)] at this; omega
  · have := congrArg BitVec.toNat eq
    rw [e, BitVec.toNat_add, frame_nat (by omega)] at this
    simp at this; omega
  · have := shape.listLo k k1 k2; omega

theorem Heap.static (heap : Heap r s c st cur) (shape : Shape r M) (lo : 1 ≤ j) (hj : j < 824)
    (d : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :
    s.getMem (frame j + BitVec.ofNat 64 d) = r.getMem (frame j + BitVec.ofNat 64 d) :=
  heap.outside _ (static_unwritten shape lo hj d hd h8 h0 h24)

theorem toNat_zext32 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)]

/-- Every hypothesis of `tip_event` at a tip frame with room. -/
theorem Heap.tip_inputs (heap : Heap r s c st cur) (shape : Shape r M)
    (ports : TopHash.Ports s) (ptr : s.getReg .x4 = frame j) (lo : 412 ≤ j) (hj : j < 824)
    (room : c j < cap j) :
    TopSeek.Span (s.getReg .x4) 64 ∧
    (TopSeek.word s (s.getReg .x4) 4).ult (TopSeek.word s (s.getReg .x4) 8) = true ∧
    TopSeek.word s (s.getReg .x4) 16 = 0 ∧
    TopHash.TipReady s ∧ TopHash.Space s ∧ Fits (M (j/2)) ∧
    TopHash.modulus s = divisor (M (j/2)) ∧
    (TopHash.start s).toNat % 8 = 0 ∧
    (TopHash.start s).toNat + 32 * c j = (TopHash.slot s).toNat ∧
    (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES ∧
    (s.getReg .x4).toNat % 8 = 0 ∧
    (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat := by
  have fj := frame_nat (j := j) (by omega)
  have st0 := heap.start j (by omega) hj
  have en := heap.finish j (by omega) hj
  have llo := shape.listLo j (by omega) hj
  have lal := shape.listAlign j (by omega) hj
  have ltop := shape.listTop j (by omega) hj
  have startN : (TopHash.start s).toNat = listStart r j := by
    rw [TopHash.start, ptr, toNat_zext32, ← st0]; rfl
  have slotN : (TopHash.slot s).toNat = listStart r j + 32 * c j := by
    rw [TopHash.slot, ptr, toNat_zext32, ← en]; rfl
  have g (d : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :=
    heap.static shape (j := j) (by omega) hj d hd h8 h0 h24
  have limitN : (TopSeek.word s (frame j) 8).toNat = listStart r j + 32 * cap j := by
    rw [word_lo s _ 8 rfl rfl, lo32, g 8 (by decide) (by decide) (by decide) (by decide)]
    exact shape.limit j (by omega) hj
  have endN : (TopSeek.word s (frame j) 4).toNat = listStart r j + 32 * c j := by
    rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32, ← en]
    rfl
  have span : TopSeek.Span (frame j) 64 := by
    unfold TopSeek.Span; rw [fj]; unfold MEMORY_BYTES; omega
  have hspan : TopHash.Span (frame j) 64 := ⟨by rw [fj]; omega, by rw [fj]; unfold MEMORY_BYTES; omega,
    by rw [fj]; omega⟩
  have parentEq : TopHash.parent s = frame (j/2) := by
    rw [TopHash.parent, ptr]
    have e := g 16 (by decide) (by decide) (by decide) (by decide)
    have p := shape.parent j (by omega) hj
    rw [hi32] at p
    rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, e]; exact p
  have pf := frame_nat (j := j/2) (by omega)
  have pspan : TopHash.Span (frame (j/2)) 64 := ⟨by rw [pf]; omega,
    by rw [pf]; unfold MEMORY_BYTES; omega, by rw [pf]; omega⟩
  obtain ⟨fit, md⟩ := shape.modulus (j/2) (by omega) (by omega)
  have modEq : TopHash.modulus s = divisor (M (j/2)) := by
    rw [TopHash.modulus, parentEq]
    have e := heap.static shape (j := j/2) (by omega) (by omega) 8 (by decide) (by decide)
      (by decide) (by decide)
    rw [hi32] at md
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, e]; exact md
  have tripleEq : TopHash.triple s = lo32 r (frame j + 40) := by
    rw [TopHash.triple, ptr, lo32]
    rw [show (40 : Word) = BitVec.ofNat 64 40 from rfl,
      g 40 (by decide) (by decide) (by decide) (by decide)]
  refine ⟨by rw [ptr]; exact span, ?_, ?_, ⟨ports, by rw [ptr]; exact hspan, ?_⟩,
    ⟨by rw [ptr]; exact hspan, by rw [parentEq]; exact pspan, ⟨?_, ?_, ?_⟩, ?_, ?_⟩,
    fit, modEq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ptr]; simp only [BitVec.ult, decide_eq_true_eq]; rw [endN, limitN]; omega
  · rw [ptr, word_lo s _ 16 rfl rfl, lo32, g 16 (by decide) (by decide) (by decide) (by decide)]
    have l := shape.left j (by omega) hj
    rw [lo32, if_neg (by omega)] at l
    exact l
  · rw [tripleEq]; exact shape.nodes j lo hj
  · rw [slotN]; omega
  · rw [slotN]; unfold MEMORY_BYTES; omega
  · rw [slotN]; omega
  · rw [ptr, slotN, fj]; omega
  · rw [parentEq, slotN, pf]; omega
  · rw [startN]; omega
  · rw [startN, slotN]
  · rw [slotN]; unfold MEMORY_BYTES; omega
  · rw [ptr, fj]; omega
  · rw [ptr, startN, fj]; omega

#print axioms static_unwritten
#print axioms Heap.static
#print axioms Heap.tip_inputs

end Alias29.U2752.SignerLog.HT3Walk
