import ShrinkCarry2752
import Uniform2754RimArithmeticDefPack

/-! Shrink2752.md, guard bank polynomial test. -/
namespace ShrinkGuard2752
open Polynomial Finset ShrinkCarry2752
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
  (packed_digit)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 16000

abbrev Row := ℕ → ℕ

def readRow (f : Row) (R : ℕ) := ∑ i ∈ range 49, f i * R^i

def dot (d : List ℕ) (fs : List Row) (g : Row → ℕ) :=
  (List.zipWith (· * ·) d (fs.map g)).sum

def test (d : List ℕ) (fs : List Row) (p : Row) (D : ℕ) : Bool :=
  let y := fun R => dot d fs (fun f => readRow f R)
  let x := fun R => D * readRow p R
  decide (y 1 < 2^1024) && decide (x 1 < 2^1024) &&
    fits 1024 49 (x (2^1024)) (y (2^1024))

noncomputable section
def poly (f : Row) : Polynomial ℕ := ∑ i ∈ range 49, C (f i) * X^i

def mix (d : List ℕ) (fs : List Row) :=
  (List.zipWith (fun a f => C a * poly f) d fs).sum

theorem poly_coeff (f : Row) (i : ℕ) (hi : i < 49) :
    (poly f).coeff i = f i := by
  simp [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hi, eq_comm]

theorem poly_eval (f : Row) (R : ℕ) : (poly f).eval R = readRow f R := by
  simp only [poly, readRow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem mix_coeff (d : List ℕ) (fs : List Row) (i : ℕ) (hi : i < 49) :
    (mix d fs).coeff i = dot d fs (fun f => f i) := by
  unfold mix dot
  induction d generalizing fs with
  | nil => simp
  | cons a d ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, coeff_add,
        coeff_C_mul, poly_coeff f i hi, ih]

theorem mix_eval (d : List ℕ) (fs : List Row) (R : ℕ) :
    (mix d fs).eval R = dot d fs (fun f => readRow f R) := by
  unfold mix dot
  induction d generalizing fs with
  | nil => simp
  | cons a d ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, eval_add,
        eval_mul, eval_C, poly_eval, ih]

theorem getLane (P : Polynomial ℕ) (h : P.eval 1 < 2^1024) (i : ℕ) :
    lane 1024 (P.eval (2^1024)) i = P.coeff i := by
  rw [lane, pow_mul]
  exact packed_digit i _ P h

theorem test_le (d : List ℕ) (fs : List Row) (p : Row) (D : ℕ)
    (h : test d fs p D = true) (i : ℕ) (hi : i < 49) :
    dot d fs (fun f => f i) ≤ p i * D := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  have y := getLane (mix d fs) (by rw [mix_eval]; exact h.1.1) i
  have x := getLane (C D * poly p) (by rw [eval_mul, eval_C, poly_eval]; exact h.1.2) i
  rw [mix_eval, mix_coeff d fs i hi] at y
  rw [eval_mul, eval_C, poly_eval, coeff_C_mul, poly_coeff p i hi, Nat.mul_comm D (p i)] at x
  rw [← y, ← x]
  exact fits_le _ _ _ _ h.2 i hi

#print axioms poly_coeff
#print axioms poly_eval
#print axioms mix_coeff
#print axioms mix_eval
#print axioms getLane
#print axioms test_le
end
end ShrinkGuard2752
