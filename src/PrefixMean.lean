import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import RootFitsLayout
namespace Short2755.Primary.RootGame.PrefixMean
open Distinct
noncomputable section
set_option maxHeartbeats 3200000
variable {p : ℚ} (hp : 0 ≤ p) (up : p ≤ 1)
    {f : ℕ → ℚ} (z : f 0 = 0) (inc : Monotone f)

def seen (p : ℚ) (n : ℕ) := 1 - (1-p)^n

theorem step (n : ℕ) : seen p (n+1) = (1-p)*seen p n + p := by
  unfold seen
  rw [pow_succ]
  ring

include hp up in
theorem bounds (n : ℕ) :
    0 ≤ seen p n ∧ seen p n ≤ n*p ∧ (n:ℚ)*p ≤ seen p n * (1+n*p) := by
  induction n with
  | zero => norm_num [seen]
  | succ n ih =>
    rw [step,Nat.cast_succ]
    have h := sub_nonneg.mpr up
    obtain ⟨nn,le,lim⟩ := ih
    refine ⟨by positivity,by nlinarith,?_⟩
    have b : 0 ≤ (1-p)^n := pow_nonneg h _
    have c := mul_le_mul_of_nonneg_right lim h
    unfold seen at *
    nlinarith only [c,mul_nonneg hp
      (sub_nonneg.mpr (pow_le_one₀ (n:=n) h (by linarith))),mul_nonneg (sq_nonneg p) b]

include hp up inc in
theorem rises (n : ℕ) (i : ℕ) : single p f n i ≤ single p f n (i+1) := by
  induction n generalizing i with
  | zero => exact inc (Nat.le_succ i)
  | succ n ih =>
    simp only [single]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih i) (sub_nonneg.mpr up))
      (mul_le_mul_of_nonneg_left (ih _) hp)

include hp up inc z in
theorem before (n : ℕ) : single p f n 0 ≤ seen p n * single p f n 1 := by
  induction n with
  | zero => simp [seen,single,z]
  | succ n ih =>
    have h : single p f n 1 ≤ single p f (n+1) 1 := by
      simp only [single]
      linarith only [mul_le_mul_of_nonneg_left (rises hp up inc n 1) hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (bounds hp up _).1)
    rw [single,step]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr up)]

include hp up inc z in
theorem cross {m n : ℕ} (h : m ≤ n) :
    single p f m 0 * seen p n ≤ seen p m * single p f n 0 := by
  induction n, h using Nat.le_induction with
  | base => exact (mul_comm _ _).le
  | succ n h ih =>
    have t : single p f m 0 ≤ seen p m * single p f n 1 := by
      apply (before hp up z inc m).trans
      apply mul_le_mul_of_nonneg_left _ (bounds hp up _).1
      exact monotone_nat_of_le_succ (f := fun k => single p f k 1) (fun k => by
        simp only [single]
        linarith only [mul_le_mul_of_nonneg_left (rises hp up inc k 1) hp]) h
    simp only [step,single]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr up),
      mul_le_mul_of_nonneg_left t hp]

include up inc z in
theorem thin (pos : 0 < p) {m n : ℕ} (h : m ≤ n) :
    n * single p f m 0 ≤ m * (1+n*p) * single p f n 0 := by
  have nn (k : ℕ) : 0 ≤ single p f k 0 := by
    induction k with
    | zero => exact z.ge
    | succ k ih =>
      rw [single]
      linarith only [ih,mul_le_mul_of_nonneg_left (rises pos.le up inc k 0) pos.le]
  have a := mul_le_mul_of_nonneg_left (bounds pos.le up n).2.2 (nn m)
  have b := mul_le_mul_of_nonneg_right ((cross pos.le up z inc h).trans
    (mul_le_mul_of_nonneg_right (bounds pos.le up m).2.1 (nn n)))
    (by positivity : (0:ℚ) ≤ 1+n*p)
  apply le_of_mul_le_mul_left _ pos
  linarith only [a,b]
#print axioms thin
end
end Short2755.Primary.RootGame.PrefixMean
