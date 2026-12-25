import VerificationDrawEstimate

/-! Quotient correction given the two limbs of the initial remainder and
the two limbs of the modulus. Computing those limbs is a separate step.
Three unsigned branches compare the high words first. The low words are
needed only for equal high words. All paths leave at the same PC. -/

namespace Alias29.U2752.DrawSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

/-- Compare two little-endian pairs, conditionally incrementing q. -/
structure Correct where
  q : Reg
  rh : Reg
  rl : Reg
  nh : Reg
  nl : Reg
  nz : q ≠ .x0

namespace Correct

def pair (s : MachineState) (h l : Reg) :=
  (s.getReg h).toNat * 2^64 + (s.getReg l).toNat

def cursor (s : MachineState) (delta : Word) := s.setPC (s.pc + delta)

private theorem hop (s : MachineState) (p d : Word) (a b : Reg) (off : BitVec 13)
    (e : p + (if (s.getReg a).toNat < (s.getReg b).toNat then signExtend13 off else 4) = d) :
    ordinaryStep (cursor s p) (.base (.BLTU a b off)) = some (cursor s d) := by
  change some (execInstrBr (cursor s p) (.BLTU a b off)) = _
  rw [execInstrBr]
  simp only [cursor, MachineState.getReg_setPC, BitVec.ult_eq_decide, decide_eq_true_eq]
  split <;> rename_i h
  · rw [if_pos h] at e
    change some (s.setPC (s.pc + p + signExtend13 off)) = _
    rw [BitVec.add_assoc, e]
  · rw [if_neg h] at e
    change some (s.setPC (s.pc + p + 4)) = _
    rw [BitVec.add_assoc, e]

variable (r : Correct) {s : MachineState} {im : Image}

structure Code (im : Image) (s : MachineState) : Prop where
  less : fetch im s = some (.base (.BLTU r.rh r.nh 16))
  more : fetch im (cursor s 4) = some (.base (.BLTU r.nh r.rh 8))
  low : fetch im (cursor s 8) = some (.base (.BLTU r.rl r.nl 8))
  inc : fetch im (cursor s 12) = some (.base (.ADDI r.q r.q 1))

def cost (s : MachineState) :=
  if (s.getReg r.rh).toNat < (s.getReg r.nh).toNat then 1
  else if (s.getReg r.nh).toNat < (s.getReg r.rh).toNat then 3
  else if (s.getReg r.rl).toNat < (s.getReg r.nl).toNat then 3 else 4

def finish (s : MachineState) :=
  if pair s r.rh r.rl < pair s r.nh r.nl then cursor s 16
  else execInstrBr (cursor s 12) (.ADDI r.q r.q 1)

theorem run (code : r.Code im s) :
    Steps im s (r.cost s) (r.cost s) (r.finish s) := by
  have entry : cursor s 0 = s := by
    change s.setPC (s.pc + 0#64) = s
    rw [BitVec.add_zero]
    rfl
  have lr := (s.getReg r.rl).isLt
  have ln := (s.getReg r.nl).isLt
  have inc : Steps im (cursor s 12) 1 1 (execInstrBr (cursor s 12) (.ADDI r.q r.q 1)) :=
    .step code.inc rfl (.refl _)
  have f := code.less
  rw [← entry] at f
  suffices Steps im (cursor s 0) (r.cost s) (r.cost s) (r.finish s) by rwa [entry] at this
  unfold cost finish pair
  by_cases a : (s.getReg r.rh).toNat < (s.getReg r.nh).toNat
  · rw [if_pos a, if_pos (by omega)]
    exact .step f (hop s 0 16 _ _ _ (by rw [if_pos a]; rfl)) (.refl _)
  rw [if_neg a]
  have first : Steps im (cursor s 0) 1 1 (cursor s 4) :=
    .step f (hop s 0 4 _ _ _ (by rw [if_neg a]; rfl)) (.refl _)
  by_cases b : (s.getReg r.nh).toNat < (s.getReg r.rh).toNat
  · rw [if_pos b, if_neg (by omega)]
    exact first.trans (.step code.more (hop s 4 12 _ _ _ (by rw [if_pos b]; rfl)) inc)
  rw [if_neg b]
  have both : Steps im (cursor s 0) 2 2 (cursor s 8) :=
    first.trans (.step code.more (hop s 4 8 _ _ _ (by rw [if_neg b]; rfl)) (.refl _))
  by_cases c : (s.getReg r.rl).toNat < (s.getReg r.nl).toNat
  · rw [if_pos c, if_pos (by omega)]
    exact both.trans (.step code.low (hop s 8 16 _ _ _ (by rw [if_pos c]; rfl)) (.refl _))
  · rw [if_neg c, if_neg (by omega)]
    exact both.trans (.step code.low (hop s 8 12 _ _ _ (by rw [if_neg c]; rfl)) inc)

/-- The remainder fits in two registers even when the estimate is short
by one. Compare it with the modulus to recover the quotient. -/
theorem residual {l : ℕ} (hl : l < 4) (x : BitVec 144) :
    let n := newNX l
    let q := estimate l x
    let z := x.toNat - q.toNat * n
    z < 2^113 ∧ (if z < n then q else q + 1).toNat = x.toNat / n := by
  obtain ⟨hn, _, lim, size, _⟩ := widths l hl
  obtain ⟨lo, hi⟩ := estimate_bounds hl x
  have hq : x.toNat / newNX l < 2^33 := (Nat.div_lt_iff_lt_mul hn).mpr (x.isLt.trans_le lim)
  have md := Nat.mod_lt x.toNat hn
  have e := Nat.mod_add_div' x.toNat (newNX l)
  dsimp only
  rcases (show x.toNat / newNX l = (estimate l x).toNat ∨
      x.toNat / newNX l = (estimate l x).toNat + 1 by omega) with h|h
  · rw [h] at e
    rw [if_pos (by omega)]
    exact ⟨by omega, h.symm⟩
  · rw [h, Nat.add_mul, one_mul] at e
    have fit : (estimate l x).toNat + (1 : Word).toNat < 2^64 := by
      change (estimate l x).toNat + 1 < 2^64
      omega
    rw [if_neg (by omega), BitVec.toNat_add_of_lt fit]
    exact ⟨by omega, h.symm⟩

theorem quotient {l : ℕ} (hl : l < 4) (x : BitVec 144) (code : r.Code im s)
    (hq : s.getReg r.q = estimate l x)
    (hn : pair s r.nh r.nl = newNX l)
    (hz : pair s r.rh r.rl = x.toNat - (s.getReg r.q).toNat * newNX l) :
    let u := r.finish s
    let n := r.cost s
    Steps im s n n u ∧ n ≤ 4 ∧ u.pc = s.pc + 16 ∧
    (u.getReg r.q).toNat = x.toNat / newNX l ∧
    (∀ p, u.getMem p = s.getMem p) ∧ ∀ i, i ≠ r.q → u.getReg i = s.getReg i := by
  refine ⟨r.run code, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cost
    split_ifs <;> decide
  · unfold finish
    split
    · rfl
    · change s.pc + 12 + 4 = _
      rw [BitVec.add_assoc]
      rfl
  · have e := (residual hl x).2
    rw [finish, hz, hn, hq]
    split <;> rename_i h
    · rw [if_pos h] at e
      rw [cursor, MachineState.getReg_setPC, hq]
      exact e
    · rw [if_neg h] at e
      simp only [execInstrBr, cursor, MachineState.getReg_setPC, MachineState.getReg_setReg_eq r.nz, hq]
      exact e
  · intro p
    unfold finish
    split <;> simp only [execInstrBr, cursor, MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro i h
    unfold finish
    split <;> simp only [execInstrBr, cursor, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
end Correct

#print axioms Correct.run
#print axioms Correct.residual
#print axioms Correct.quotient
end Alias29.U2752.DrawSteps
