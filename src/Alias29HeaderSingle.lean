import Alias29HeaderFree
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 1400000
theorem secant {x C : ℝ} (hx : 1 ≤ x) {n L : ℕ} (hn : n ≤ L) (hl : 0 < L)
    (hc : x^L ≤ C) : x^n ≤ 1+(C-1)*n/L := by
  have h0 : 0 < (L:ℝ) := by exact_mod_cast hl
  have h : (n:ℝ) ≤ (L:ℝ) := by exact_mod_cast hn
  have he := (convexOn_rpow_left (show 0 < x by linarith)).2
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (L:ℝ))
    (show 0 ≤ 1-(n:ℝ)/L by rw [sub_nonneg, div_le_iff₀ h0]; simpa)
    (show 0 ≤ (n:ℝ)/L by positivity) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ h0.ne',Real.rpow_natCast,
    Real.rpow_zero,mul_one] at he
  refine he.trans ?_
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ (n:ℝ)/L by positivity)
  refine (add_le_add le_rfl hh).trans_eq ?_
  ring

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def mass (p : Ω → ℝ) (F : Finset Ω) := ∑ i ∈ F, p i

theorem ind (p : Ω → ℝ) (F : Finset Ω) (v : ℝ) :
    (∑ i, p i * (if i ∈ F then v else 0)) = mass p F*v := by
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_mem univ F (fun i => p i*v), univ_inter, mass, sum_mul]

def correction (x : ℝ) (q b : ℕ) (I J : ℕ → Finset Ω) (k : ℕ) (i : Ω) :=
  (if i ∈ I k then ip x q b k else 0) + (if i ∈ J k then fp x q b k else 0)

theorem average_corr {q b t r : ℕ} (hq : q ≤ 78) (hr : 1 ≤ r) (p : Ω → ℝ)
    (I J : ℕ → Finset Ω)
    (hi : ∀ k < 5, r ≤ b*2^k ∧ mass p (I k) ≤ ((b*2^k-r:ℕ):ℝ)/2048 ∧
      mass p (J k) ≤ (↑(2*r):ℝ)/2048) :
    (∑ i, p i * ∑ k ∈ range 5, correction (base q t) q b I J k i) ≤
      (supplement q b t:ℝ)/(2048*R^2) := by
  rw [← total_prem,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  obtain ⟨h0,h1,h2⟩ := hi k hk'
  unfold correction
  simp_rw [mul_add,sum_add_distrib,ind]
  have hx : 0 ≤ base q t := le_trans zero_le_one (ge q t)
  have a : 0 ≤ ip (base q t) q b k :=
    mul_nonneg (pow_nonneg hx _) (sub_nonneg.mpr (one_le_pow₀ (ge q t)))
  have b' : 0 ≤ fp (base q t) q b k :=
    mul_nonneg (pow_nonneg hx _) (sub_nonneg.mpr (one_le_pow₀ (ge q t)))
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 a) (mul_le_mul_of_nonneg_right h2 b')).trans ?_
  rw [← div_eq_mul_inv, div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div, mul_comm (2048:ℝ),← div_div]
  exact div_le_div_of_nonneg_right (charge_rate hq hk' hr h0) (by norm_num)

theorem single {q b t r u : ℕ} (hq : q ≤ 78) (hr : 1 ≤ r) (hu : u ∣ R) (hu' : 0 < u)
    (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (I J : ℕ → Finset Ω) (ok : Finset Ω) (Y : Ω → ℕ) (X : Ω → ℝ)
    (hi : ∀ k < 5, r ≤ b*2^k ∧ mass p (I k) ≤ ((b*2^k-r:ℕ):ℝ)/2048 ∧
      mass p (J k) ≤ (↑(2*r):ℝ)/2048)
    (ha : mass p ok ≤ (((u-1:ℕ):ℝ)/u))
    (hy : ∀ i, Y i ≤ lim q b)
    (hm : (∑ i, p i * Y i) ≤ (m q b:ℝ)/2048)
    (hd : ∀ i, X i ≤ base q t ^ Y i +
      ∑ k ∈ range 5, correction (base q t) q b I J k i) :
    (∑ i, p i * (if i ∈ ok then X i else 0)) ≤ (B q u b t:ℝ)/R := by
  have hp6 : 0 < weight q 6 := positive ⟨q,by omega⟩ ⟨6,by decide⟩
  have hl : 0 < lim q b := by unfold lim; omega
  let C : ℝ := (expU q t (lim q b):ℝ)/R
  have he : base q t^lim q b ≤ C := exp_upper hp6 _ _
  have hc : 1 ≤ C := (one_le_pow₀ (ge q t)).trans he
  have hn : 0 ≤ (C-1)/lim q b := div_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg _)
  have point (i : Ω) : (if i ∈ ok then X i else 0) ≤
      (if i ∈ ok then (1:ℝ) else 0) + ((C-1)/lim q b)*Y i +
      ∑ k ∈ range 5, correction (base q t) q b I J k i := by
    by_cases h : i ∈ ok
    · rw [if_pos h,if_pos h,div_mul_eq_mul_div]
      exact (hd i).trans (add_le_add (secant (ge _ _) (hy i) hl he) le_rfl)
    · rw [if_neg h,if_neg h,zero_add]
      have hx : 0 ≤ base q t := le_trans zero_le_one (ge q t)
      apply add_nonneg (mul_nonneg hn (Nat.cast_nonneg _))
      refine sum_nonneg (fun k _ => ?_)
      unfold correction ip fp
      split_ifs <;> apply add_nonneg <;>
        first | exact le_rfl | exact mul_nonneg (pow_nonneg hx _) (sub_nonneg.mpr (one_le_pow₀ (ge q t)))
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (point i) (hp i))).trans ?_
  simp only [mul_add,sum_add_distrib,ind,mul_one]
  simp_rw [mul_left_comm (p _) ((C-1)/lim q b),← mul_sum]
  refine le_trans ?_ (budget hp6 hu hu')
  refine add_le_add (add_le_add ha ?_) (average_corr hq hr p I J hi)
  refine (mul_le_mul_of_nonneg_left hm hn).trans_eq ?_
  unfold C
  ring
end
end Alias29.Header.Price
