import VerifierForwardColumns

/-! Read each field of the word at 5184 + 8*i. Nothing is assumed
about the previous contents of this part of the verifier's memory. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

/-- The first seven bytes are fully overwritten, the last byte is kept. -/
theorem unpack_row (old x y b : Word) (c d : BitVec 8) :
    let w := packed old x y b c d
    extractHalfword w 0 = x.truncate 16 ∧ extractHalfword w 1 = y.truncate 16 ∧
    extractByte w 4 = b.truncate 8 ∧ extractByte w 5 = c ∧ extractByte w 6 = d ∧
    extractByte w 7 = extractByte old 7 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    interval_cases i <;> simp [w, packed, fields, extractByte, extractHalfword,
      replaceByte, replaceHalfword]

/-- Natural readings of one saved word. `seed` is the owner column
before row zero, and `route` contains the direction bits. -/
structure RowWord (w : Word) (seed route i cap digit : Nat) : Prop where
  own : (extractHalfword w 0).toNat = column seed route (i+1)
  sib : (extractHalfword w 1).toNat = sibling seed route i
  turn : (extractByte w 4).toNat = direction route i
  degree : (extractByte w 5).toNat = cap
  value : (extractByte w 6).toNat = digit

variable {s t : MachineState} {i seed route cap digit : Nat} {w : Word}

/-- For a bounded incoming owner, both halfwords name genuine and
distinct columns and byte four is a bit. -/
theorem RowWord.bounds (r : RowWord w seed route i cap digit) (h : seed < 2049) :
    (extractHalfword w 0).toNat < 2049 ∧ (extractHalfword w 1).toNat < 2049 ∧
    extractHalfword w 0 ≠ extractHalfword w 1 ∧ (extractByte w 4).toNat < 2 := by
  rw [← BitVec.toNat_inj.ne, r.own, r.sib, r.turn]
  exact ⟨column_lt h _ _, sibling_lt _ _ _, children_ne _ _ _, direction_lt _ _⟩

theorem item_read (h : (s.getMem 4368).toNat < 2049) (i : Nat) :
    RowWord (item s i) (s.getMem 4368).toNat (s.getMem 4360).toNat i
      (s.getByte (capAt i)).toNat (s.getByte (digitAt i)).toNat ∧
    extractByte (item s i) 7 = extractByte (s.getMem (slot i)) 7 := by
  unfold item
  obtain ⟨x, y, b, c, d, saved⟩ := unpack_row (s.getMem (slot i)) (ownIndex s (i+1))
    (reduce (next (ownIndex s i) (bits s i) ^^^ 1)) (bits s i &&& 1)
    (s.getByte (capAt i)) (s.getByte (digitAt i))
  refine ⟨⟨?_, ?_, ?_, congrArg BitVec.toNat c, congrArg BitVec.toNat d⟩, saved⟩
  · rw [x, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, own_nat h]
    exact Nat.mod_eq_of_lt ((column_lt h _ _).trans (by decide : 2049 < 2^16))
  · rw [y, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, sibling_nat h]
    exact Nat.mod_eq_of_lt ((sibling_lt _ _ _).trans (by decide : 2049 < 2^16))
  · rw [b, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bit_nat]
    exact Nat.mod_eq_of_lt ((direction_lt _ _).trans (by decide : 2 < 2^8))

/-- All the rows left in memory at the guard, for arbitrary data and
digit buffers. Only the incoming owner has to be bounded. -/
theorem Guard.read (g : Guard s t) (h : (s.getMem 4368).toNat < 2049) (hi : i < 46) :
    RowWord (t.getMem (slot i)) (s.getMem 4368).toNat (s.getMem 4360).toNat i
      (s.getByte (capAt i)).toNat (s.getByte (digitAt i)).toNat ∧
    extractByte (t.getMem (slot i)) 7 = extractByte (s.getMem (slot i)) 7 := by
  rw [g.saved i hi]
  exact item_read h i

end Alias29.U2752.Verifier.Forward
