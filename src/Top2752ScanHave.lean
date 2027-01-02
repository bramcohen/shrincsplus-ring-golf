import Top2752ScanPartner

/-!
# The two ways into `have` at a represented join

Status: proves that both entries to the partner scan set up `Have`; not shown: the scan itself
(`Top2752ScanPartner`).

Statements, for join `P` (`1 ≤ P < 412`), `t` = STEP of `P`, x7 = 0:
* `resume_have`: at `resume` (`TopSeek.loc base 18`) with x4 = the drawing child
  `2P + t mod 2`, whose PARENT word is frame `P`, and the partner child's START at its list,
  the machine is at `have` in 6 steps with `Have _ P t 0`, memory unchanged.
* `live_have`: at `join` (`TopSeek.loc base 6`) with x4 = frame `P` and
  CUR = START of the partner list + 32·`k`, the machine is at `have` in 9 steps with
  `Have _ P t k`, memory unchanged.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (Kept field loc)
set_option autoImplicit false

private theorem pairs : ∀ P, P < 412 → addr (2 * P) ^^^ 64 = addr (2 * P + 1) ∧
    addr (2 * P + 1) ^^^ 64 = addr (2 * P) ∧ addr (2 * P) + 64 = addr (2 * P + 1) := by
  decide +kernel

private theorem lists_big : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat := by
  decide +kernel

theorem word_half (m : MachineState) (p : Word) (k : Nat) (hk : k < 16) :
    TopSeek.word m p (4 * k) = BitVec.ofNat 64 (half m (p + BitVec.ofNat 64 (k / 2 * 8)) (k % 2)) := by
  unfold TopSeek.word half
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by decide)),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by decide))]
  interval_cases k <;> rfl

theorem side_ofNat (t : Nat) (ht : t < 2^32) :
    TopSeek.side (BitVec.ofNat 64 t) = BitVec.ofNat 64 (t % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.side, BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl]
  simp only [BitVec.toNat_ofNat, Nat.and_one_is_mod]
  rw [Nat.mod_eq_of_lt (show t < 2^64 by omega), Nat.mod_eq_of_lt (show t % 2 < 2^64 by omega)]

private theorem ofNat_toNat' (x : Word) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem frame0' (j : Nat) : frameAt j 0 = addr j := by
  simp [frameAt]

variable {im : Image} {base : Word} {s : MachineState}

theorem resume_have (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 18) {P : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (p4 : s.getReg .x4 = addr (2 * P + stepOf s P % 2))
    (mode : s.getReg .x7 = 0) (st : Static s (2 * P + stepOf s P % 2))
    (oStart : startOf s (partnerFrame P (stepOf s P)) =
      (lists (partnerFrame P (stepOf s P))).toNat) :
    ∃ u, Steps im s 6 6 u ∧ u.pc = loc base 24 ∧ Kept s u ∧ Have u P (stepOf s P) 0 := by
  have t2 := Nat.mod_lt (stepOf s P) (show 0 < 2 by decide)
  obtain ⟨E1, E2, -⟩ := pairs P hP2
  have sib : addr (2 * P + stepOf s P % 2) ^^^ 64 = addr (partnerFrame P (stepOf s P)) := by
    rcases Nat.mod_two_eq_zero_or_one (stepOf s P) with e | e
    · rw [partnerFrame, if_pos e, e, Nat.add_zero]; exact E1
    · rw [partnerFrame, if_neg (by omega), e]; exact E2
  have par : field s 20 = addr P := by
    have := field_half p4 5 (by decide)
    rw [show 4 * 5 = 20 from rfl] at this
    rw [this]
    show BitVec.ofNat 64 (half s (frameAt _ 16) 1) = _
    rw [st.parent,
      show (2 * P + stepOf s P % 2) / 2 = P by omega, ofNat_toNat']
  obtain ⟨u, run, upc, k, u4, u9, u8, u13, u14, u16⟩ := TopSeek.resume c pc
    (by rw [p4]; exact span_frame (by omega)) (by rw [par]; exact span_frame (by omega))
    (by rw [p4, sib]; exact span_frame (by rw [partnerFrame]; split <;> omega))
  have stepW : TopSeek.word s (field s 20) 24 = BitVec.ofNat 64 (stepOf s P) := by
    rw [par, show (24 : Nat) = 4 * 6 from rfl, word_half _ _ 6 (by decide)]
    rfl
  refine ⟨u, run, upc, k, u4.trans par, u9.trans p4, by rw [u8, p4, sib], by rw [u13, stepW],
    by rw [u14, stepW, side_ofNat _ (show stepOf s P < 2^32 from half_lt _ _ _)], ?_, (k.regs .x7 (by decide)).trans mode⟩
  rw [u16, p4, sib, first_half, ← frame0', ← startOf, oStart, slotAt, Nat.mul_zero, Nat.add_zero]

theorem live_have (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 6) {P k : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (p4 : s.getReg .x4 = addr P) (mode : s.getReg .x7 = 0)
    (st : Static s P)
    (cur : curOf s P = (lists (partnerFrame P (stepOf s P))).toNat + 32 * k) :
    ∃ u, Steps im s 9 9 u ∧ u.pc = loc base 24 ∧ Kept s u ∧ Have u P (stepOf s P) k := by
  have t2 := Nat.mod_lt (stepOf s P) (show 0 < 2 by decide)
  obtain ⟨E1, E2, E3⟩ := pairs P hP2
  have big := lists_big (partnerFrame P (stepOf s P)) (by rw [partnerFrame]; split <;> omega)
  obtain ⟨u, run, upc, ch⟩ := join_live c pc (by omega) p4 (by omega)
  have f16 : field s 16 = addr (2 * P) := by
    have := field_half p4 4 (by decide)
    rw [show 4 * 4 = 16 from rfl] at this
    rw [this]
    show BitVec.ofNat 64 (half s (frameAt P 16) 0) = _
    rw [st.left, if_pos hP2, ofNat_toNat']
  have f24 : field s 24 = BitVec.ofNat 64 (stepOf s P) := field_half p4 6 (by decide)
  have f28 : field s 28 = BitVec.ofNat 64 (curOf s P) := field_half p4 7 (by decide)
  have lv : TopSeek.live s = true := by
    rw [TopSeek.live, f28, cur]
    apply bne_iff_ne.mpr
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := half_lt s (frameAt P 24) 1; unfold curOf at cur; omega)] at this
    simp at this
    omega
  have fr := ch.frame
  simp only [lv, Bool.true_or, if_true] at fr
  have sd := side_ofNat (stepOf s P) (half_lt _ _ _)
  refine ⟨u, run, upc, ch.toKept, fr.trans p4, ?_, ?_, by rw [ch.step, f24],
    by rw [ch.bit, f24, sd], by rw [ch.cursor, f28, cur]; rfl, (ch.regs .x7 (by decide)).trans mode⟩
  · rw [ch.drawn, TopSeek.draw, f16, f24, TopSeek.offset, sd]
    rcases Nat.mod_two_eq_zero_or_one (stepOf s P) with e | e
    · rw [e, Nat.add_zero, show (BitVec.ofNat 64 0 <<< (6 : Nat) : Word) = 0 by decide,
        add_zero]
    · rw [e]; exact E3
  · rw [ch.partner, TopSeek.other, f16, f24, TopSeek.offset, sd]
    rcases Nat.mod_two_eq_zero_or_one (stepOf s P) with e | e
    · rw [e, partnerFrame, if_pos e]; exact E3
    · rw [e, partnerFrame, if_neg (by omega),
        show (BitVec.ofNat 64 1 <<< (6 : Nat) ^^^ 64 : Word) = 0 by decide, add_zero]

end Alias29.U2752.Top.Mem
