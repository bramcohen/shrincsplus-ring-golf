import Uniform2754OutsideTripleAgeSchedule
import Uniform2754OutsideTripleHistoricalRatio
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
set_option maxHeartbeats 1400000

private theorem collect {I : Type} [DecidableEq I] (S : Finset I) (z : I → ℕ)
    (f g : ℕ → ℚ) (base : f 0 = 1) (p : ∀ n, 0 < f n) (pg : ∀ n, 0 < g n)
    (step : ∀ n,f (n+1) = f n * g n) (m : Monotone g) :
    (∏ i ∈ S,f (z i)) ≤ f (∑ i ∈ S,z i) := by

  have pair (a b : ℕ) : f a * f b ≤ f (a+b) := by
    induction b with
    | zero => simp [base]
    | succ b h =>
      rw [←Nat.add_assoc,step (a+b),step b,←mul_assoc]
      exact mul_le_mul h (m (by omega)) (pg _).le (p _).le
  induction S using Finset.induction_on with
  | empty => simp [base]
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (mul_le_mul_of_nonneg_left ih (p _).le).trans (pair ..)

variable {I : Type} [DecidableEq I] (S : Finset I) (z : I → ℕ)
theorem collectF (q a : ℕ) :
    (∏ i ∈ S,F (rate q a) (z i)) ≤ F (rate q a) (∑ i ∈ S,z i) := by
  apply collect S z _ (rate q a) (by simp [F]) (Fpos q a)
    (fun n => by unfold rate; positivity) (prod_range_succ _)
  intro i j h
  unfold rate
  gcongr

theorem collectG {q a : ℕ} (ha : 0 < a) (h : a ≤ q) :
    (∏ i ∈ S,G (rate q a) (z i)) ≤ G (rate q a) (∑ i ∈ S,z i) := by
  have u : (1:ℚ) ≤ (q:ℚ)/a := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h
  exact collect S z _ _ (by simp [G,F]) (Gpos q a)
    (fun n => by positivity)
    (Gstep ha (by omega)) (Historical.ratioMono _ u)

def word (q d r : ℕ) : ℚ := (q:ℚ)^d * requests q d * sendRelease q r * anyRelease q r

theorem collectWord {q : ℕ} (hq : 3 ≤ q) (d r : I → ℕ) :
    (∏ i ∈ S,word q (d i) (r i)) ≤ word q (∑ i ∈ S,d i) (∑ i ∈ S,r i) := by
  simp only [word,requests,sendRelease,anyRelease,prod_mul_distrib,prod_pow_eq_pow_sum]
  have A := collectF S d q 3
  have B := collectF S d q 1
  have C := collectG S r (by decide : 0 < 3) hq
  have D := collectG S r (by decide : 0 < 1) (by omega : 1 ≤ q)
  have P (a) : 0 ≤ ∏ i ∈ S,F (rate q a) (d i) := prod_nonneg fun _ _ => (Fpos ..).le
  have Q (a) : 0 ≤ ∏ i ∈ S,G (rate q a) (r i) := prod_nonneg fun _ _ => (Gpos ..).le
  have T := mul_le_mul_of_nonneg_left (mul_le_mul A B (P _) (Fpos ..).le)
    (by positivity : (0:ℚ) ≤ q^(∑ i ∈ S,d i))
  have U := mul_le_mul T C (Q _) (mul_nonneg (by positivity) (mul_nonneg (Fpos ..).le (Fpos ..).le))
  exact mul_le_mul U D (Q _) (mul_nonneg
    (mul_nonneg (by positivity) (mul_nonneg (Fpos ..).le (Fpos ..).le)) (Gpos ..).le)

#print axioms collectWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
