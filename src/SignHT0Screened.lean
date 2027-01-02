import SignHT0Screen
import Uniform2752ScreenCensus

/-! Equivalence of the concrete HT0 screen and the count screen on a
valid unranked word. The width and target are the 2,752-byte values. -/
namespace Alias29.U2752.Signer.HT0Screen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Hits)
open Finset

variable {d : Nat → Nat} {w : (layer 0).Word} {p j x : Nat} {bs : Row}

private theorem widths (i : Fin 21) : (layer 0).widths i = 54 :=
  Uniform2752.CountScreen.geometry.2.2 0 (by decide) i

private theorem below_count (d : Nat → Nat) (n : Nat) :
    below d n = ∑ i ∈ range n, if d i < 53 then 1 else 0 := by
  induction n with
  | zero => simp [below]
  | succ n ih => rw [below, sum_range_succ, ih]

theorem count_eq (valid : (layer 0).Valid w) (matchDigits : ∀ i : Fin 21, d i.val = w i) :
    below d 21 + Uniform2753.CountScreen.starts (layer 0).widths w = 21 := by
  rw [below_count, ← Fin.sum_univ_eq_sum_range (fun i => if d i < 53 then (1 : Nat) else 0),
    Uniform2753.CountScreen.starts, card_filter]
  change (∑ i : Fin 21, if d i.val < 53 then (1 : Nat) else 0) +
    (∑ i : Fin 21, if w i = (layer 0).widths i - 1 then (1 : Nat) else 0) = 21
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : Fin 21, (1 : Nat) := by
      refine sum_congr rfl (fun i _ => ?_)
      have hi := valid.1 i
      rw [widths i] at hi
      rw [matchDigits i, widths i]
      split_ifs <;> omega
    _ = 21 := by simp

/-- The sentinel 54 represents an absent pair. Every actual visit is
recorded at its one-based threshold. -/
def threshold (p j : Nat) : Row → Nat
  | [] => 54
  | b :: bs => if b = p then j+1 else threshold p (j+1) bs

private theorem later (small : x < 54) (hit : threshold p j bs ≤ x) : j < x := by
  induction bs generalizing j with
  | nil => simp only [threshold] at hit; omega
  | cons b bs ih =>
    rw [threshold] at hit
    split at hit
    · exact hit
    · exact lt_trans (Nat.lt_succ_self j) (ih hit)

private theorem flag {b : Nat} (h : b < 10) :
    (word (2^b)).getLsbD p = true ↔ b = p := by
  have bound : (2 : Nat)^b < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp [BitVec.getLsbD, nat_word bound, Nat.testBit_two_pow, eq_comm]

private theorem visits_bit (m : Word) (small : x < 54) (bounds : ∀ b ∈ bs, b < 10) :
    (visits x j m bs).getLsbD p = true ↔
      m.getLsbD p = true ∨ threshold p j bs ≤ x := by
  induction bs generalizing j m with
  | nil => simp [visits, threshold, not_le.mpr small]
  | cons b bs ih =>
    rw [visits]
    split
    · rename_i stop
      exact (or_iff_left (fun hit => (not_lt.mpr (Nat.le_of_lt_succ stop)) (later small hit))).symm
    · rename_i go
      rw [ih _ (fun i hi => bounds i (by simp [hi])), BitVec.getLsbD_or, Bool.or_eq_true,
        flag (bounds b (by simp)), threshold]
      by_cases eq : b = p
      · simp [eq, not_lt.mp go]
      · simp [eq]

theorem mask_bit (d : Nat → Nat) (n : Nat) (m : Word) (rs : List Row)
    (small : ∀ i : Fin rs.length, d (12+(n+i.val)) < 54)
    (bounds : ∀ bs ∈ rs, ∀ b ∈ bs, b < 10) :
    (mask d n m rs).getLsbD p = true ↔ m.getLsbD p = true ∨
      ∃ i : Fin rs.length, threshold p 0 (rs.get i) ≤ d (12+(n+i.val)) := by
  induction rs generalizing n m with
  | nil => simp [mask]
  | cons bs rs ih =>
    have hd : d (12+n) < 54 := small ⟨0, by simp⟩
    have tail (i : Fin rs.length) : d (12+(n+1+i.val)) < 54 := by
      rw [show n+1+i.val = n+i.succ.val by rw [Fin.val_succ]; omega]
      exact small i.succ
    rw [mask, ih (n+1) _ tail (fun z h => bounds z (by simp [h])),
      visits_bit m hd (bounds bs (by simp)), or_assoc]
    apply or_congr Iff.rfl
    constructor
    · rintro (h|⟨i,h⟩)
      · exact ⟨⟨0,by simp⟩,h⟩
      · rw [show n+1+i.val = n+i.succ.val by rw [Fin.val_succ]; omega] at h
        exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      cases i using Fin.cases with
      | zero => exact .inl h
      | succ i =>
        right
        refine ⟨i,?_⟩
        rw [show n+1+i.val = n+i.succ.val by rw [Fin.val_succ]; omega]
        exact h

set_option maxHeartbeats 2400000 in
private theorem threshold_eq : ∀ p < 64, ∀ i : Fin 9,
    threshold p 0 (rows.get i) = if p < 9 then (layer 0).cap p i else 54 := by
  decide +kernel

private theorem bit_iff (valid : (layer 0).Valid w) (matchDigits : ∀ i : Fin 21, d i.val = w i)
    (hp : p < 64) : (mask d 0 0 rows).getLsbD p = true ↔
      p < 9 ∧ Hits (layer 0).plain ((layer 0).cap p) w := by
  have val (i : Fin 9) : d (12+(0+i.val)) = w (Fin.natAdd 12 i) := by
    rw [Nat.zero_add]
    exact matchDigits (Fin.natAdd 12 i)
  have small (i : Fin 9) : d (12+(0+i.val)) < 54 := by
    rw [val]
    exact (valid.1 (Fin.natAdd 12 i)).trans_eq (widths _)
  rw [mask_bit d 0 0 rows small (by decide)]
  simp only [show (0 : Word) = 0#64 from rfl, BitVec.getLsbD_zero, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨i,hit⟩
    rw [threshold_eq p hp i] at hit
    split at hit
    · rename_i h
      exact ⟨h,i,hit.trans_eq (val i)⟩
    · exact absurd hit (not_le.mpr (small i))
  · rintro ⟨h,i,hit⟩
    refine ⟨i,?_⟩
    rw [threshold_eq p hp i, if_pos h,val i]
    exact hit

theorem mask_iff (valid : (layer 0).Valid w) (matchDigits : ∀ i : Fin 21, d i.val = w i) :
    mask d 0 0 rows = 511 ↔ (layer 0).Covers w := by
  have full : ∀ p < 64, (511 : Word).getLsbD p = true ↔ p < 9 := by decide
  constructor
  · intro eq p hp
    exact ((bit_iff valid matchDigits (p := p) (by change p < 9 at hp; omega)).mp
      (by rw [eq]; exact (full p (by change p < 9 at hp; omega)).mpr hp)).2
  · intro covered
    apply BitVec.eq_of_getLsbD_eq
    intro p hp
    apply Bool.eq_iff_iff.mpr
    rw [bit_iff valid matchDigits hp, full p hp]
    exact and_iff_left_of_imp (covered p)

theorem passed_iff (valid : (layer 0).Valid w) (matchDigits : ∀ i : Fin 21, d i.val = w i) :
    passed d ↔ (layer 0).Screened w := by
  have count := count_eq valid matchDigits
  rw [passed, mask_iff valid matchDigits, Uniform2753.CountScreen.Row.Screened,
    and_iff_right valid, and_comm]
  exact and_congr_right (fun _ => by omega)

theorem Done.accepted {s t : MachineState} (out : Done s t) (valid : (layer 0).Valid w)
    (matchDigits : ∀ i : Fin 21, digits s i.val = w i) :
    t.getReg .x10 = 1 ↔ (layer 0).Screened w := by
  rw [out.result, ← passed_iff valid matchDigits, answer]
  by_cases pass : passed (digits s)
  · rw [if_pos pass]
    exact iff_of_true rfl pass
  · rw [if_neg pass]
    exact iff_of_false (by split <;> decide) pass

end Alias29.U2752.Signer.HT0Screen
