import Uniform2754IncompleteD1Convex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Uniform2754.D1.Fresh
open Finset

structure Shape (c : ℕ) (f : ℕ → ℚ) : Prop where
  mono : Monotone f
  convex : rising f c

variable {c k : ℕ} {f g : ℕ → ℚ}

theorem drawShape (a : ℕ) (hk : k ≤ c) : Shape c (draw k a) :=
  ⟨drawMono k a,fun i j hi hj => drawRising k a i j (hk.trans hi) hj⟩

theorem Shape.const (c : ℕ) (b : ℚ) : Shape c (fun _ => b) :=
  ⟨fun _ _ _ => le_rfl,fun _ _ _ _ => le_rfl⟩

theorem Shape.scale (h : Shape c f) {b : ℚ} (nn : 0 ≤ b) :
    Shape c (fun q => b * f q) := by
  refine ⟨fun _ _ le => mul_le_mul_of_nonneg_left (h.mono le) nn,?_⟩
  intro i j hi hj
  simp only [←mul_sub]
  exact mul_le_mul_of_nonneg_left (h.convex i j hi hj) nn

theorem Shape.sum {I : Type} (s : Finset I) (v : I → ℕ → ℚ)
    (hv : ∀ i ∈ s, Shape c (v i)) : Shape c (fun q => ∑ i ∈ s, v i q) := by
  refine ⟨fun _ _ le => sum_le_sum (fun i hi => (hv i hi).mono le),?_⟩
  intro l r hl hr
  rw [←sum_sub_distrib,←sum_sub_distrib]
  exact sum_le_sum fun i hi => (hv i hi).convex l r hl hr

def interpolate (l q r : ℕ) (L R : ℚ) :=
  (((r:ℚ)-q)*L + ((q:ℚ)-l)*R) / ((r:ℚ)-l)

def envelope (c l q r : ℕ) (L R : ℚ) :=
  if c ≤ l ∧ l < r then interpolate l q r L R else R

theorem Shape.bound (h : Shape c f) {l q r : ℕ} (hl : l ≤ q) (hr : q ≤ r)
    {L R : ℚ} (low : c ≤ l → l < r → f l ≤ L) (high : f r ≤ R) :
    f q ≤ envelope c l q r L R := by
  unfold envelope
  split
  · rename_i ok
    apply (le_div_iff₀ (sub_pos.mpr (show (l:ℚ) < r by exact_mod_cast ok.2))).mpr
    rw [mul_comm]
    refine (h.convex.chord ok.1 hl hr).trans ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (low ok.1 ok.2) (sub_nonneg.mpr (by exact_mod_cast hr)))
      (mul_le_mul_of_nonneg_left high (sub_nonneg.mpr (by exact_mod_cast hl)))
  exact (h.mono hr).trans high

theorem basisPos {u : ℚ} (hu : 1 < u) {q : ℕ} (le : c ≤ q) : 0 < basis u q c := by
  have pos : 0 < u := zero_lt_one.trans hu
  exact mul_pos (pow_pos (div_pos (sub_pos.mpr hu) pos) _)
    (by exact_mod_cast Nat.descFactorial_pos.mpr le)

theorem priceBetween {u : ℚ} (hu : 1 < u) (h : Shape c f)
    {l q r : ℕ} (hc : c ≤ q) (hl : l ≤ q) (hr : q ≤ r)
    {L R : ℚ} (low : c ≤ l → l < r → basis u l c * f l ≤ L)
    (high : basis u r c * f r ≤ R) :
    basis u q c * f q ≤ basis u q c *
      envelope c l q r (L / basis u l c) (R / basis u r c) := by
  apply mul_le_mul_of_nonneg_left _ (basisPos hu hc).le
  apply h.bound hl hr
  · intro cl lt
    rw [le_div_iff₀ (basisPos hu cl),mul_comm]
    exact low cl lt
  rw [le_div_iff₀ (basisPos hu (hc.trans hr)),mul_comm]
  exact high

theorem priceUpper {u : ℚ} (hu : 1 < u) (h : Shape c f)
    {q r : ℕ} (hc : c ≤ q) (hr : q ≤ r) {R : ℚ}
    (high : basis u r c * f r ≤ R) :
    basis u q c * f q ≤ basis u q c * (R / basis u r c) := by
  apply mul_le_mul_of_nonneg_left _ (basisPos hu hc).le
  refine (h.mono hr).trans ?_
  rw [le_div_iff₀ (basisPos hu (hc.trans hr)),mul_comm]
  exact high

#print axioms priceUpper
#print axioms priceBetween
#print axioms Shape.sum
end Uniform2754.D1.Fresh
