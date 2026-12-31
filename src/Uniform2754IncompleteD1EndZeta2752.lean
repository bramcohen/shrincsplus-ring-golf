import Uniform2754IncompleteEndFold
import Uniform2754IncompleteWordZeta

/-! The marked terminal word distribution via sixteen separate polynomials.
See docs/reduction/D1EndZeta2752.md. -/
namespace Uniform2754.IncompleteEndFold.Zeta2752
open Finset Polynomial IncompleteWord IncompleteWordZeta
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

def poly (p : ℕ → ℚ≥0) (x : ℚ≥0) (A B : Law) (S k n r : ℕ) :=
  C x * lawPoly (live p 0) S ^ k * lawPoly A S ^ (n-r) * lawPoly B S ^ r

def share (n r : ℕ) := (n.choose r : ℚ≥0) * (n.factorial : ℚ≥0)⁻¹

theorem mark_succ (p : ℕ → ℚ≥0) (x : ℚ≥0) (A B : Law) (S k n r : ℕ) :
    poly p x A B S k n r * lawPoly B S = poly p x A B S k (n+1) (r+1) := by
  simp only [poly, Nat.add_sub_add_right, pow_succ, mul_assoc]

theorem plain_step (p : ℕ → ℚ≥0) (x : ℚ≥0) (A B : Law) (S k n r i : ℕ) :
    (poly p x A B S k n r * lawPoly A S).coeff i * share n r =
      (poly p x A B S k (n+1) r).coeff i * share n r := by
  by_cases le : r ≤ n
  · have eq : poly p x A B S k n r * lawPoly A S = poly p x A B S k (n+1) r := by
      unfold poly
      rw [show n+1-r = n-r+1 by omega, pow_succ]
      ring
    rw [eq]
  simp [share, Nat.choose_eq_zero_of_lt (lt_of_not_ge le)]

theorem share_succ (n r : ℕ) :
    share (n+1) (r+1) = (share n (r+1) + share n r) * (n+1 : ℚ≥0)⁻¹ := by
  rw [share, Nat.choose_succ_succ, Nat.cast_add, inv_fact_succ]
  unfold share
  ring

theorem end_zeta (p : ℕ → ℚ≥0) (x : ℚ≥0) (A B : Law)
    (S : ℕ) (hs : S < 16) (k n r i : ℕ) :
    zD (fun m j => endDist p x A B k n m j r) S i =
      (poly p x A B S k n r).coeff i * share n r := by
  have hz : S &&& 0 = 0 := by simp
  induction n generalizing r i with
  | zero =>
    cases r with
    | zero =>
      simp only [endDist, if_true, poly, share, Nat.sub_zero, pow_zero, mul_one,
        Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, inv_one]
      exact start_zeta p x 0 S hs (by decide) hz k i
    | succ r =>
      have no : Nat.choose 0 (r+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [endDist, share, no, zD]
  | succ n ih =>
    cases r with
    | zero =>
      simp only [endDist, mpush, lt_self_iff_false, if_false, add_zero]
      rw [push_poly _ _ _ _ S hs (by decide) hz _ _ (ih 0)]
      rw [←mul_assoc, plain_step, mul_assoc]
      simp only [share, Nat.choose_zero_right, Nat.cast_one, one_mul, inv_fact_succ]
    | succ r =>
      simp only [endDist, mpush, Nat.succ_pos, if_true, Nat.add_sub_cancel]
      rw [zD_add, push_poly _ _ _ _ S hs (by decide) hz _ _ (ih (r+1)),
        push_poly _ _ _ _ S hs (by decide) hz _ _ (ih r), mark_succ, share_succ]
      rw [←mul_assoc, plain_step]
      ring

theorem end_closed (p : ℕ → ℚ≥0) (x : ℚ≥0) (A B : Law)
    (m : ℕ) (hm : m < 16) (k n r i : ℕ) :
    (endDist p x A B k n m i r : ℚ) =
      ∑ S ∈ range 16, (mob m S : ℚ) *
        (((poly p x A B S k n r).coeff i * share n r : ℚ≥0) : ℚ) := by
  refine (mobius (fun a j => endDist p x A B k n a j r) m i hm).trans ?_
  apply sum_congr rfl
  intro S hs
  rw [end_zeta p x A B S (mem_range.mp hs)]

#print axioms mark_succ
#print axioms plain_step
#print axioms share_succ
#print axioms end_zeta
#print axioms end_closed
end
end Uniform2754.IncompleteEndFold.Zeta2752
