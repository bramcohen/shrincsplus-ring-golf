import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Star

namespace Uniform2754.HighEndpoint.Maclaurin

open Finset

/-- Tangent-line (Bernoulli) bound: `u^(r+1) + (r+1) h u^r ≤ (u+h)^(r+1)`. -/
lemma pow_succ_add_ge (u h : ℝ) (hu : 0 ≤ u) (huh : 0 ≤ u + h) (r : ℕ) :
    u ^ (r + 1) + ((r : ℝ) + 1) * h * u ^ r ≤ (u + h) ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_left ih huh
    have h2 : 0 ≤ ((r : ℝ) + 1) * h ^ 2 * u ^ r := by positivity
    have e1 : (u + h) * (u ^ (r + 1) + ((r : ℝ) + 1) * h * u ^ r) =
        u ^ (r + 1 + 1) + (((r + 1 : ℕ) : ℝ) + 1) * h * u ^ (r + 1)
          + ((r : ℝ) + 1) * h ^ 2 * u ^ r := by push_cast; ring
    have e2 : (u + h) ^ (r + 1 + 1) = (u + h) * (u + h) ^ (r + 1) := by ring
    linarith

/-- The one-step inequality: Maclaurin for the configuration `(x, u, …, u)`. -/
lemma key (k r : ℕ) (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    (k.choose (r + 1) : ℝ) * u ^ (r + 1) + x * ((k.choose r : ℝ) * u ^ r) ≤
      ((k + 1).choose (r + 1) : ℝ) * ((x + k * u) / ((k + 1 : ℕ) : ℝ)) ^ (r + 1) := by
  have hc : ((k + 1).choose (r + 1) : ℝ) = (k.choose r : ℝ) + (k.choose (r + 1) : ℝ) := by
    rw [Nat.choose_succ_succ']; push_cast; ring
  have hm : ((k : ℝ) + 1) * (k.choose r : ℝ) =
      ((k + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k r
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set h := (x - u) / ((k : ℝ) + 1) with hh
  have he : (x + k * u) / ((k + 1 : ℕ) : ℝ) = u + h := by
    rw [hh]; push_cast; field_simp; ring
  have huh : 0 ≤ u + h := by
    rw [← he]; positivity
  have hb := pow_succ_add_ge u h hu huh r
  have hC : (0 : ℝ) ≤ ((k + 1).choose (r + 1) : ℝ) := by positivity
  have hb' := mul_le_mul_of_nonneg_left hb hC
  have hxh : x = u + ((k : ℝ) + 1) * h := by rw [hh]; field_simp; ring
  rw [he]
  calc (k.choose (r + 1) : ℝ) * u ^ (r + 1) + x * ((k.choose r : ℝ) * u ^ r)
      = ((k + 1).choose (r + 1) : ℝ) * u ^ (r + 1)
          + (((k : ℝ) + 1) * (k.choose r : ℝ)) * h * u ^ r := by
        rw [hc, hxh]; ring
    _ = ((k + 1).choose (r + 1) : ℝ) * (u ^ (r + 1) + ((r : ℝ) + 1) * h * u ^ r) := by
        rw [hm]; ring
    _ ≤ _ := hb'

lemma key' (k r : ℕ) (x T : ℝ) (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T = k * (T / k)) :
    (k.choose (r + 1) : ℝ) * (T / k) ^ (r + 1) + x * ((k.choose r : ℝ) * (T / k) ^ r) ≤
      ((k + 1).choose (r + 1) : ℝ) * ((x + T) / ((k + 1 : ℕ) : ℝ)) ^ (r + 1) := by
  have := key k r x (T / k) hx (by positivity)
  have e : x + T = x + k * (T / k) := by rw [← hT]
  rw [e]; exact this

theorem esymm_le_choose_mul_mean_pow {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (r : ℕ) :
    ∑ t ∈ s.powersetCard r, ∏ i ∈ t, p i ≤ (s.card.choose r : ℝ) * ((∑ i ∈ s, p i) / s.card) ^ r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert a t ha ih =>
    have hpt : ∀ i ∈ t, 0 ≤ p i := fun i hi => hp i (mem_insert_of_mem hi)
    have hpa : 0 ≤ p a := hp a (mem_insert_self a t)
    cases r with
    | zero => simp
    | succ r =>
      have hdisj : Disjoint (powersetCard (r + 1) t) ((powersetCard r t).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨v, -, rfl⟩ := mem_image.1 hu'
        exact ha ((mem_powersetCard.1 hu).1 (mem_insert_self a v))
      have hinj : Set.InjOn (insert a) (powersetCard r t : Set (Finset ι)) := by
        intro v hv w hw hvw
        have hav : a ∉ v := fun h => ha ((mem_powersetCard.1 hv).1 h)
        have haw : a ∉ w := fun h => ha ((mem_powersetCard.1 hw).1 h)
        rw [← erase_insert hav, hvw, erase_insert haw]
      rw [powersetCard_succ_insert ha, sum_union hdisj, sum_image hinj]
      have hins : ∑ v ∈ powersetCard r t, ∏ i ∈ insert a v, p i =
          p a * ∑ v ∈ powersetCard r t, ∏ i ∈ v, p i := by
        rw [mul_sum]
        refine sum_congr rfl fun v hv => ?_
        have hav : a ∉ v := fun h => ha ((mem_powersetCard.1 hv).1 h)
        rw [prod_insert hav]
      rw [hins, card_insert_of_notMem ha, sum_insert ha]
      have hT0 : 0 ≤ ∑ i ∈ t, p i := sum_nonneg hpt
      have hT : ∑ i ∈ t, p i = (t.card : ℝ) * ((∑ i ∈ t, p i) / t.card) := by
        rcases Nat.eq_zero_or_pos t.card with h0 | h0
        · rw [card_eq_zero.1 h0]; simp
        · have : (t.card : ℝ) ≠ 0 := by positivity
          field_simp
      calc _ ≤ (t.card.choose (r + 1) : ℝ) * ((∑ i ∈ t, p i) / t.card) ^ (r + 1)
            + p a * ((t.card.choose r : ℝ) * ((∑ i ∈ t, p i) / t.card) ^ r) :=
            add_le_add (ih hpt (r + 1)) (mul_le_mul_of_nonneg_left (ih hpt r) hpa)
        _ ≤ _ := key' t.card r (p a) _ hpa hT0 hT

theorem esymm_le_choose_mul_mean_pow_rat {ι : Type*} (s : Finset ι) (p : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (r : ℕ) :
    ∑ t ∈ s.powersetCard r, ∏ i ∈ t, p i ≤ (s.card.choose r : ℚ) * ((∑ i ∈ s, p i) / s.card) ^ r := by
  have h := esymm_le_choose_mul_mean_pow s (fun i => (p i : ℝ))
    (fun i hi => by exact_mod_cast hp i hi) r
  exact_mod_cast h

theorem prod_one_add_le {ι : Type*} (s : Finset ι) (p : ι → ℚ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (x : ℚ) (hx : 0 ≤ x) :
    ∏ i ∈ s, (1 + p i * x) ≤ (1 + (∑ i ∈ s, p i) / s.card * x) ^ s.card := by
  classical
  rw [prod_one_add, powerset_card_biUnion,
    sum_biUnion (fun i _ j _ hij => s.pairwise_disjoint_powersetCard hij),
    show (1 + (∑ i ∈ s, p i) / s.card * x) = (∑ i ∈ s, p i) / s.card * x + 1 by ring, add_pow]
  refine sum_le_sum fun r _ => ?_
  have hL : ∑ t ∈ powersetCard r s, ∏ i ∈ t, p i * x =
      (∑ t ∈ powersetCard r s, ∏ i ∈ t, p i) * x ^ r := by
    rw [sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 ht).2]
  rw [hL, one_pow, mul_one, mul_pow, mul_comm _ (s.card.choose r : ℚ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (esymm_le_choose_mul_mean_pow_rat s p hp r) (pow_nonneg hx r)

end Uniform2754.HighEndpoint.Maclaurin

#print axioms Uniform2754.HighEndpoint.Maclaurin.esymm_le_choose_mul_mean_pow
#print axioms Uniform2754.HighEndpoint.Maclaurin.esymm_le_choose_mul_mean_pow_rat
#print axioms Uniform2754.HighEndpoint.Maclaurin.prod_one_add_le
