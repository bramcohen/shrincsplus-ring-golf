import SignPackBits

/-! A checked path through one digit in the 2,752-byte signer.
At the Horner entry the discarded-bit test has succeeded, the low
bits have been ORed into the strip, and x14 holds the high part.
Radix and accumulator overflow checks belong to Horner. -/

namespace Alias29.U2752.Signer.PackDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 900000

variable {s t : MachineState} {w p i j : Nat}

def cost (w p : Nat) := splitCost w + if w = 0 then 0 else Insert.cost p

def changeAt (s : MachineState) (w p : Nat) (a : Word) : Word :=
  if w = 0 then 0 else Insert.patch p (low s w) (mid s w) a

structure Output (s t : MachineState) (w p : Nat) : Prop where
  pc : t.pc = 0x6998
  regs : Keep s t
  fields : t.getReg .x3 = s.getReg .x3 - 24
  cursor : t.getReg .x4 = word p
  upper : t.getReg .x14 = (field s).extractLsb' w 64
  mem : ∀ a, t.getMem a = s.getMem a ||| changeAt s w p a

theorem Output.frame (out : Output s t w p) (lo : 640 ≤ p) (hi : p ≤ 21032)
    (a : Word) (away : a.toNat < 80 ∨ 2832 ≤ a.toNat) : t.getMem a = s.getMem a := by
  rw [out.mem, changeAt, Insert.patch_zero lo hi _ _ _ away, ite_self]
  exact BitVec.or_zero

theorem Output.high_nat (out : Output s t w p) (fits : (field s).toNat < 2^(64+w)) :
    (t.getReg .x14).toNat = (field s).toNat / 2^w := by
  rw [out.upper, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : Nat)^w)).mpr
      (by rw [← pow_add]; exact fits))]

theorem changeAt_bit (s : MachineState) (lim : w < 128) (hp : p ≤ 21032)
    (hj : j < 354) (hi : i < 64) :
    (changeAt s w p (word (8*j))).getLsbD i =
      if p ≤ 64*j+i ∧ 64*j+i < p+w then (field s).getLsbD (64*j+i-p) else false := by
  rw [changeAt]
  split
  · rw [if_neg (by omega : ¬(p ≤ 64*j+i ∧ 64*j+i < p+w))]
    rw [show (0 : Word) = 0#64 from rfl, BitVec.getLsbD_zero]
  · rw [patch_bit _ _ hp hj hi, low_bit s lim]
    split_ifs <;> first | rfl | omega

/-- The OR uses the input field at exactly the requested bit positions.
A caller with the prior bits there cleared obtains ordinary insertion. -/
theorem Output.bit (out : Output s t w p) (lim : w < 128) (hp : p ≤ 21032)
    (hj : j < 354) (hi : i < 64) :
    (t.getMem (word (8*j))).getLsbD i =
      ((s.getMem (word (8*j))).getLsbD i ||
        if p ≤ 64*j+i ∧ 64*j+i < p+w then (field s).getLsbD (64*j+i-p) else false) := by
  rw [out.mem, BitVec.getLsbD_or, changeAt_bit s lim hp hj hi]

theorem run (pc : s.pc = 0x68e4) (h : room s) (width : (s.getReg .x6).toNat = w)
    (lim : w < 128) (skip : w ≠ 64) (pos : (s.getReg .x4).toNat = p+w)
    (hp : p ≤ 21032) (fits : (field s).toNat < 2^(64+w)) :
    ∃ t, Steps image s (cost w p) (cost w p) t ∧ Output s t w p := by
  have r := Split.run pc h width lim skip
  rw [Split.ResultAt, if_pos ((checked_iff s lim).mpr fits)] at r
  obtain ⟨u,a,b⟩ := r
  unfold cost
  by_cases zero : w = 0
  · rw [if_pos zero, Nat.add_zero]
    refine ⟨u, a, ⟨b.pc.trans (if_pos zero), b.regs, b.fields, ?_,
      b.hi.trans (high_eq s lim), ?_⟩⟩
    · rw [b.cursor, BitVec.toNat_eq, pos, zero, nat_word (by omega), Nat.add_zero]
    · intro x
      rw [b.mem, changeAt, if_pos zero]
      exact BitVec.or_zero.symm
  rw [if_neg zero]
  have endBit : (u.getReg .x4).toNat = p + (u.getReg .x6).toNat := by rw [b.cursor, pos, b.width]
  obtain ⟨v,c,d⟩ := Insert.run (b.pc.trans (if_neg zero)) endBit hp
  refine ⟨_, a.trans c, ⟨d.pc, b.regs.trans d.regs, d.fields.trans b.fields, d.cursor,
    d.high.trans (b.hi.trans (high_eq s lim)), ?_⟩⟩
  intro x
  rw [d.mem, b.mem, (b.pair zero).1, (b.pair zero).2, changeAt, if_neg zero]

/-- A nonzero discarded bit takes the early failure branch before any
output store. This path does not need a valid strip cursor. -/
theorem rejected (pc : s.pc = 0x68e4) (h : room s) (width : (s.getReg .x6).toNat = w)
    (lim : w < 128) (skip : w ≠ 64) (tooBig : 2^(64+w) ≤ (field s).toNat) :
    ∃ t, Steps image s (failureCost s w) (failureCost s w) t ∧ Split.State s t w ∧ t.pc = 0x68dc := by
  have r := Split.run pc h width lim skip
  rw [Split.ResultAt, if_neg (mt (checked_iff s lim).mp (not_lt.mpr tooBig))] at r
  exact r

end Alias29.U2752.Signer.PackDigit
