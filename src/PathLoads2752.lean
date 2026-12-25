import PathMemory2752

/-! §3.4. Two RV64 sequences implementing a nonempty low field of at
most 64 bits. The instruction fetches and the pointer in x8 are premises.
No instruction depends on signature contents. Bits above the field in
x28 are unspecified. For wider fields, split at 64 bits with `halves`. -/

namespace Alias29.U2752.PathMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

theorem halves (s : MachineState) (pos n : Nat) :
    read s pos (n+64) = read s (pos+64) n ++ read s pos 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  split
  · rename_i h
    rw [bit s hi, bit s h]
  · rw [bit s hi, bit s (show i-64 < n by omega),
      show pos+64+(i-64) = pos+i by omega]

variable {s : MachineState} {pos len : Nat} {im : Image}

private theorem shifted_read (s : MachineState) (fits : pos%64 + len ≤ 64) :
    ((word s (pos/64) >>> (pos%64)).extractLsb' 0 len) = read s pos len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have small := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) fits
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, bit s hi,
    ← step_index, ← Nat.mod_add_mod, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add, Nat.add_zero]

private theorem joined_read (s : MachineState) (pos : Nat) (small : len ≤ 64) :
    ((word s (pos/64) >>> (pos%64) ||| word s (pos/64+1) <<< (64-pos%64)).extractLsb' 0 len) =
      read s pos len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := Nat.lt_of_lt_of_le hi small
  have hp := Nat.mod_lt pos (by decide : 0 < 64)
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, bit s hi, ← step_index, ← Nat.mod_add_mod]
  simp only [hi, h, decide_true, Bool.true_and]
  generalize pos%64 = d at *
  by_cases low : d+i < 64
  · rw [Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low]
    simp [show i < 64-d by omega]
  · have q : (d+i)/64 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt low), Nat.mod_eq_sub_mul_div, q]
    simp [show ¬i < 64-d by omega, show i-(64-d) = d+i-64 by omega]

private theorem first (bound : pos + len ≤ 22016) (nz : 0 < len) : pos/64 < 344 := by
  exact Nat.div_lt_of_lt_mul (show pos < 64*344 by omega)

private theorem second (bound : pos + len ≤ 22016) (cross : 64 < pos%64 + len) :
    pos/64 + 1 < 344 := by
  have h : 2 ≤ span pos len := by
    have hm := Nat.mod_lt pos (by decide : 0 < 64)
    unfold span
    split
    · omega
    · rw [Nat.le_div_iff_mul_le (by decide)]
      exact Nat.add_le_add_right cross 63
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (window bound)

def lower (s : MachineState) := execInstrBr s (.LD .x28 .x8 0)
def right (s : MachineState) (pos : Nat) :=
  execInstrBr (lower s) (.SRLI .x28 .x28 (BitVec.ofNat 6 (pos%64)))
def upper (s : MachineState) (pos : Nat) := execInstrBr (right s pos) (.LD .x29 .x8 8)
def left (s : MachineState) (pos : Nat) :=
  execInstrBr (upper s pos) (.SLLI .x29 .x29 (BitVec.ofNat 6 (64-pos%64)))
def joined (s : MachineState) (pos : Nat) := execInstrBr (left s pos) (.OR .x28 .x28 .x29)

private theorem load_step (rd : Reg) {j : Nat} {off : BitVec 12}
    (a : s.getReg .x8 + signExtend12 off = addr j) (safe : j < 344) :
    ordinaryStep s (.base (.LD rd .x8 off)) = some (execInstrBr s (.LD rd .x8 off)) := by
  have ok : memoryArgumentsValid s (.LD rd .x8 off) = true := by
    change accessValid (s.getReg .x8 + signExtend12 off) 8 = true
    rw [a]
    exact (aligned safe).2.2.2
  exact if_pos ok

private theorem start (safe : pos/64 < 344) (ptr : s.getReg .x8 = addr (pos/64))
    (h1 : fetch im s = some (.base (.LD .x28 .x8 0)))
    (h2 : fetch im (lower s) = some (.base (.SRLI .x28 .x28 (BitVec.ofNat 6 (pos%64))))) :
    Steps im s 2 2 (right s pos) ∧
      (right s pos).getReg .x28 = word s (pos/64) >>> (pos%64) := by
  have a : s.getReg .x8 + signExtend12 0 = addr (pos/64) := by
    rw [ptr, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero]
  have step := load_step .x28 a safe
  refine ⟨.step h1 step (.step h2 rfl (.refl _)), ?_⟩
  change s.getMem (s.getReg .x8 + signExtend12 0) >>> (BitVec.ofNat 6 (pos%64)).toNat = _
  rw [a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt pos (by decide : 0 < 64))]
  rfl

/-- The last word of the signature is sufficient even for a field ending
exactly at bit 22016. No load beyond the signature is required. -/
theorem one_word (bound : pos + len ≤ 22016) (nz : 0 < len) (fits : pos%64 + len ≤ 64)
    (ptr : s.getReg .x8 = addr (pos/64))
    (h1 : fetch im s = some (.base (.LD .x28 .x8 0)))
    (h2 : fetch im (lower s) = some (.base (.SRLI .x28 .x28 (BitVec.ofNat 6 (pos%64))))) :
    Steps im s 2 2 (right s pos) ∧
      ((right s pos).getReg .x28).extractLsb' 0 len = read s pos len ∧
      (right s pos).getReg .x8 = s.getReg .x8 ∧ (right s pos).mem = s.mem := by
  obtain ⟨run, value⟩ := start (first bound nz) ptr h1 h2
  exact ⟨run, by rw [value, shifted_read s fits], rfl, rfl⟩

private theorem next_addr (j : Nat) : addr j + signExtend12 8 = addr (j+1) := by
  simp only [addr, Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

/-- A crossing uses the next aligned word, still inside the signature.
The shift `64-pos%64` lies in 1..63 in this case. -/
theorem two_words (bound : pos + len ≤ 22016) (small : len ≤ 64)
    (cross : 64 < pos%64 + len) (ptr : s.getReg .x8 = addr (pos/64))
    (h1 : fetch im s = some (.base (.LD .x28 .x8 0)))
    (h2 : fetch im (lower s) = some (.base (.SRLI .x28 .x28 (BitVec.ofNat 6 (pos%64)))))
    (h3 : fetch im (right s pos) = some (.base (.LD .x29 .x8 8)))
    (h4 : fetch im (upper s pos) = some (.base (.SLLI .x29 .x29 (BitVec.ofNat 6 (64-pos%64)))))
    (h5 : fetch im (left s pos) = some (.base (.OR .x28 .x28 .x29))) :
    Steps im s 5 5 (joined s pos) ∧
      ((joined s pos).getReg .x28).extractLsb' 0 len = read s pos len ∧
      (joined s pos).getReg .x8 = s.getReg .x8 ∧ (joined s pos).mem = s.mem := by
  have safe := second bound cross
  obtain ⟨run, value⟩ := start (Nat.lt_of_succ_lt safe) ptr h1 h2
  have a : s.getReg .x8 + signExtend12 8 = addr (pos/64+1) := by rw [ptr, next_addr]
  have step := load_step (s := right s pos) (off := 8) (j := pos/64+1) .x29 a safe
  have tail : Steps im (right s pos) 3 3 (joined s pos) :=
    .step h3 step (.step h4 rfl (.step h5 rfl (.refl _)))
  refine ⟨run.trans tail, ?_, rfl, rfl⟩
  have fits : 64-pos%64 < 2^6 := by omega
  change ((right s pos).getReg .x28 |||
    s.getMem (s.getReg .x8 + signExtend12 8) <<< (BitVec.ofNat 6 (64-pos%64)).toNat).extractLsb' 0 len = _
  rw [a, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  exact joined_read s pos small

#print axioms halves
#print axioms one_word
#print axioms two_words
end Alias29.U2752.PathMemory
