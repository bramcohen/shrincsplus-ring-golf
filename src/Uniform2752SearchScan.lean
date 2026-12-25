import HonestRetryTape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One finite tape for the offer and rejection limits in §3.2.
An offer with the requested carry consumes a rejection slot only if
it fails the screen. Other carries and out-of-range draws spend just
one offer. No additional table of conditional draws is sampled. -/

namespace Uniform2752.OfferScan
open Alias29.SignRetry Finset
set_option autoImplicit false

variable {X : Type} [DecidableEq X] {hit ok wider : Finset X}

def visit (hit ok : Finset X) : Visit Unit X := fun _ _ _ x =>
  if x ∈ hit then (if x ∈ ok then .issue else .retry ()) else .skip ()

/-- Accepting more words at the same carries cannot cause exhaustion on
a tape that previously succeeded. -/
theorem monotone (sub : ok ⊆ wider) (hit : Finset X) (n k : Nat) (tape : Fin n → X)
    (fail : exhausted (visit hit wider) n k () tape = true) :
    exhausted (visit hit ok) n k () tape = true := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      by_cases m : tape 0 ∈ hit
      · have no : tape 0 ∉ wider := by
          intro h
          simp [exhausted, visit, m, h] at fail
        have no' : tape 0 ∉ ok := fun h => no (sub h)
        simp only [exhausted, visit, no, no', m, if_false, if_true] at fail ⊢
        exact ih k _ fail
      · simp only [exhausted, visit, m, if_false] at fail ⊢
        exact ih (k+1) _ fail

variable [Fintype X]

theorem failure_mono (sub : ok ⊆ wider) (hit : Finset X) (n k : Nat) :
    failure (visit hit wider) n k () ≤ failure (visit hit ok) n k () := by
  apply expect_le_expect
  intro tape _
  by_cases h : exhausted (visit hit wider) n k () tape = true
  · simp only [h, monotone sub hit n k tape h, if_true, le_refl]
  · rw [if_neg h]
    split <;> simp

/-- Fraction of the source set remaining after discarding the target. -/
def miss (source target : Finset X) : ℚ := ((source \ target).card : ℚ) / source.card

theorem recurrence (sub : ok ⊆ hit) (n k : Nat) :
    failure (visit hit ok) (n+1) (k+1) () =
      miss univ hit * failure (visit hit ok) n (k+1) () +
      ((hit \ ok).card / (Fintype.card X : ℚ)) * failure (visit hit ok) n k () := by
  rw [split_head, Fintype.expect_eq_sum_div_card, miss, card_univ]
  let f := fun j => failure (visit hit ok) n j ()
  trans (∑ x : X, ((if x ∈ univ \ hit then f (k+1) else 0) +
                     (if x ∈ hit \ ok then f k else 0))) / (Fintype.card X : ℚ)
  · apply congrArg (· / (Fintype.card X : ℚ))
    apply sum_congr rfl
    intro x _
    by_cases a : x ∈ ok
    · simp [visit, a, sub a]
    · by_cases b : x ∈ hit <;> simp [visit, a, b, f]
  · rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    unfold f
    ring

/-- The first power is the probability that no offer passes. The second
charges the rejection cap, using the fraction rejected among matching
carries. The same transition acts on both terms. -/
theorem failure_bound (sub : ok ⊆ hit) (pos : 0 < hit.card) (n k : Nat) :
    failure (visit hit ok) n k () ≤ miss univ ok ^ n + miss hit ok ^ k := by
  have posX : 0 < Fintype.card X := pos.trans_le (card_le_univ hit)
  let _ : Nonempty X := Fintype.card_pos_iff.mp posX
  let b : ℚ := (hit \ ok).card / (Fintype.card X : ℚ)
  have h₁ : miss univ hit + b = miss univ ok := by
    unfold miss b
    rw [card_univ, ← add_div, ← Nat.cast_add, card_sdiff_of_subset (subset_univ hit),
      card_sdiff_of_subset sub, card_sdiff_of_subset (subset_univ ok), card_univ]
    have := card_le_card sub
    have := card_le_univ hit
    congr 2
    omega
  have h₂ : miss univ hit * miss hit ok + b = miss hit ok := by
    unfold miss b
    rw [card_sdiff_of_subset (subset_univ hit), card_univ, Nat.cast_sub (card_le_univ hit)]
    have hu : (Fintype.card X : ℚ) ≠ 0 := by positivity
    have hh : (hit.card : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  have nonneg (x y : Finset X) : 0 ≤ miss x y := by unfold miss; positivity
  induction n generalizing k with
  | zero =>
    rw [zero_attempts, pow_zero]
    exact le_add_of_nonneg_right (pow_nonneg (nonneg _ _) _)
  | succ n ih =>
    cases k with
    | zero =>
      rw [zero_slots, pow_zero]
      exact le_add_of_nonneg_left (pow_nonneg (nonneg _ _) _)
    | succ k =>
      rw [recurrence sub]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (nonneg _ _))
        (mul_le_mul_of_nonneg_left (ih k) (by positivity))).trans_eq ?_
      rw [mul_add, mul_add, add_add_add_comm, ← add_mul, h₁, pow_succ' (miss univ ok),
        pow_succ' (miss hit ok), ← mul_assoc, ← add_mul, h₂]

#print axioms monotone
#print axioms failure_mono
#print axioms recurrence
#print axioms failure_bound
end Uniform2752.OfferScan
