import DigitScanLoop
import Uniform2752ScreenCensus

/-! A valid half rank always leaves a valid rank for the suffix.
The loop's cost on that path is affine in the chosen digit, so its
contribution can be summed using the assigned digit sum alone. -/

namespace Alias29.U2752.DigitScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Rank Uniform2752.Rank.WordScan
open Uniform2752.CountScreen (layer newV newNX unrank unrank_ok geometry)
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false

variable {im : Image} {s u : MachineState} {a n : Nat} {v r : W} {w : Digits (n+1)}

def pick (w : Digits (n+1)) (v r : W) :=
  scan (branch (build (Fin.tail w)).table v) (w 0) 0 r

theorem pick_ok (h : Fits w) (small : v.toNat < 436)
    (valid : r.toNat < (words w v.toNat).card) :
    let p := pick w v r
    p.1.toNat < w 0 ∧ p.1 ≤ v ∧
      p.2.toNat < (words (Fin.tail w) (v-p.1).toNat).card := by
  have room : w 0 < 2^64 := (h.width 0).trans_lt (by decide)
  let p := pick w v r
  let x := seek (digitBlock w v.toNat) (w 0) r.toNat
  have eq : p.1.toNat = x.1 ∧ p.2.toNat = x.2 := by
    apply scan_zero _ _ _ _ room
    intro d hd
    rw [branch_eq (w := w) (table_ok h.tail) v small,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hd.trans room)]
  rw [by_digit] at valid
  obtain ⟨lt, sub, _⟩ := seek_spec _ _ _ valid
  change x.1 < w 0 at lt
  change x.2 < digitBlock w v.toNat x.1 at sub
  have le : x.1 ≤ v.toNat := by
    by_contra bad
    simp [digitBlock, bad] at sub
  have ok : p.1 ≤ v := BitVec.le_def.mpr (eq.1.trans_le le)
  rw [digitBlock, if_pos le, ways_eq] at sub
  refine ⟨eq.1.trans_lt lt, ok, ?_⟩
  change p.2.toNat < (words _ (v-p.1).toNat).card
  rw [BitVec.toNat_sub_of_le ok, eq.1, eq.2]
  exact sub

/-- The same rank and sum registers can feed the next row. The caller
still supplies the new pointer, width and control transfer. -/
structure Decoded (s u : MachineState) (w : Digits (n+1)) (v r : W) : Prop
    extends Output s u v (pick w v r) where
  bound : (u.getReg .x18).toNat < w 0
  exactSum : (u.getReg .x13).toNat + (u.getReg .x18).toNat = v.toNat
  small : (u.getReg .x13).toNat < 436
  valid : (u.getReg .x10).toNat < (words (Fin.tail w) (u.getReg .x13).toNat).card
  cons : Fin.cons (u.getReg .x18) ((build (Fin.tail w)).run (u.getReg .x13) (u.getReg .x10)) =
    (build w).run v r

theorem halfDigit (hc : CodeAt im s.pc code)
    (aligned : a % 8 = 0) (fits : a + 8*436 ≤ MEMORY_BYTES)
    (word : ∀ i (hi : i < 436), s.getMem (BitVec.ofNat 64 (a + 8*i)) =
      (build (Fin.tail w)).table[i])
    (base : s.getReg .x8 = BitVec.ofNat 64 a)
    (sum : s.getReg .x13 = v) (rank : s.getReg .x10 = r)
    (limit : (s.getReg .x16).toNat = w 0)
    (h : Fits w) (small : v.toNat < 436) (valid : r.toNat < (words w v.toNat).card) :
    let price := hitCost ((build w).run v r 0)
    ∃ u, Steps im s price price u ∧ Decoded s u w v r ∧ price ≤ 379 := by
  let p := pick w v r
  obtain ⟨lt, le, sub⟩ := pick_ok h small valid
  obtain ⟨u, st, out, _⟩ := run hc aligned fits word base sum rank limit small (h.width 0)
  change Output s u v (pick w v r) at out
  change Steps im s (cost v (w 0) p.1) (cost v (w 0) p.1) u at st
  rw [cost, if_pos lt] at st
  have left : (u.getReg .x13).toNat = v.toNat - (pick w v r).1.toNat := by
    rw [out.sum, BitVec.toNat_sub_of_le le]
  refine ⟨u, st, ⟨out, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [out.digit]
    exact lt
  · rw [left, out.digit, Nat.sub_add_cancel (BitVec.le_def.mp le)]
  · omega
  · rw [out.rank, out.sum]
    exact sub
  · rw [out.digit, out.sum, out.rank]
    rfl
  · change 8 + 7*(pick w v r).1.toNat ≤ 379
    have := h.width 0
    omega

theorem half_cost {w : Digits n} (h : Fits w) (small : v.toNat < 436)
    (valid : r.toNat < (words w v.toNat).card) :
    (∑ i, hitCost ((build w).run v r i)) = 8*n + 7*v.toNat := by
  have total : (∑ i, ((build w).run v r i).toNat) = v.toNat := by
    change (∑ i, unpack ((build w).run v r) i) = _
    rw [half_ok h v r small valid]
    exact (mem_words.mp (half_spec _ _ _ valid).1).2
  simp only [hitCost, Finset.sum_add_distrib, ← Finset.mul_sum, total]
  simp [Nat.mul_comm]

/-- Sum only the digit scans in both halves. This excludes all caller
work such as splitting, division and advancing between rows. -/
theorem layer_cost (l : Fin 4) (index : Nat) (valid : index < newNX l.val) :
    (∑ i, (8 + 7 * unrank (layer l.val) index i)) =
      [3213,2948,3206,2955].getD l.val 0 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (unrank_ok l.isLt valid).2.1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    geometry.2.1 l.val l.isLt, smul_eq_mul]
  fin_cases l <;> rfl

#print axioms pick_ok
#print axioms halfDigit
#print axioms half_cost
#print axioms layer_cost
end Alias29.U2752.DigitScan
