import Uniform2752RetainFee

/-! Uniform2754WorkerThreeGroupedPair2752 §4/§5.4: the thermal bracket on the terminal t-grid.
`tGrid c i` is the upward integer at shift 74-8i of the installed price; the 159 doc inequalities
2^74·nums c i ≤ denominator 0·256^i·t(c,i) hold for every c, i by the ceiling division itself.
`thermal` is at most the bracket with the grid price, and that bracket is written in closed
binomial form for the three shift operators (1+E), (1+4E), (1+8E), with E the forward shift
divided by 2048. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Terminal price integer at shift 74-8i: ⌈2^74 · nums c i / (denominator 0 · 256^i)⌉. -/
def tGrid (c i : ℕ) : ℕ :=
  (2^74 * PhysicalSum.ChainRim.nums c i + (Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 * 256^i - 1)) /
    (Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 * 256^i)

/-- The grid price: the pulse at c ≥ 6, else tGrid c i · 256^i / 2^74. -/
def gridPrice (c i : ℕ) : ℚ :=
  if 6 ≤ c then pulse0 i else (tGrid c i : ℚ) * 256^i / 2^74

theorem den_pos : 0 < Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 := by
  unfold Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator
  positivity

/-- The 159 terminal checks of §5.4, for all c and i. -/
theorem tGrid_spec (c i : ℕ) :
    2^74 * PhysicalSum.ChainRim.nums c i ≤ Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 * 256^i * tGrid c i := by
  have hD : 0 < Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 * 256^i :=
    Nat.mul_pos den_pos (by positivity)
  unfold tGrid
  generalize Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 * 256^i = D at *
  generalize 2^74 * PhysicalSum.ChainRim.nums c i = N
  have h1 := Nat.div_add_mod (N + (D-1)) D
  have h2 := Nat.mod_lt (N + (D-1)) hD
  generalize (N + (D-1)) / D = Q at *
  generalize (N + (D-1)) % D = R at *
  generalize D * Q = P at *
  omega

theorem price_le_grid (c i : ℕ) : PhysicalSum.ChainRim.price c i ≤ gridPrice c i := by
  unfold PhysicalSum.ChainRim.price gridPrice
  split_ifs
  · exact le_rfl
  · have h := tGrid_spec c i
    have hD : (0 : ℚ) < Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 := by
      exact_mod_cast den_pos
    have h' : (2^74 * PhysicalSum.ChainRim.nums c i : ℚ) ≤
        Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator 0 * 256^i * tGrid c i := by
      exact_mod_cast h
    rw [div_le_div_iff₀ hD (by positivity)]
    linarith [h']

theorem mix_mono (L : List (ℚ × ℚ)) (hL : ∀ a ∈ L, 0 ≤ a.1 ∧ 0 ≤ a.2) {f g : ℕ → ℚ}
    (hfg : ∀ i, f i ≤ g i) (y : ℕ) : Signed.mix L f y ≤ Signed.mix L g y := by
  induction L generalizing y with
  | nil => exact hfg y
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ b ∈ L, 0 ≤ b.1 ∧ 0 ≤ b.2 := fun b hb => hL b (by simp [hb])
    simp only [Signed.mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hL' y) ha.1)
      (mul_le_mul_of_nonneg_left (ih hL' (y+1)) ha.2)

theorem mix_append (L M : List (ℚ × ℚ)) (f : ℕ → ℚ) (y : ℕ) :
    Signed.mix (L ++ M) f y = Signed.mix L (Signed.mix M f) y := by
  induction L generalizing y with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append, Signed.mix, ih]

/-- n copies of (1, w): the binomial expansion of (1 + w·shift)^n. -/
theorem mix_replicate (n : ℕ) (w : ℚ) (f : ℕ → ℚ) (y : ℕ) :
    Signed.mix (List.replicate n (1, w)) f y =
      ∑ k ∈ range (n+1), (n.choose k : ℚ) * w^k * f (y+k) := by
  induction n generalizing y with
  | zero => simp [Signed.mix]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [Signed.mix, one_mul, ih]
    have hA : (∑ k ∈ range (n+1), (n.choose k : ℚ) * w^k * f (y+k)) =
        (∑ k ∈ range n, (n.choose (k+1) : ℚ) * w^(k+1) * f (y+(k+1))) + f y := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one, add_zero]
    have hB : w * (∑ k ∈ range (n+1), (n.choose k : ℚ) * w^k * f (y+1+k)) =
        ∑ k ∈ range (n+1), (n.choose k : ℚ) * w^(k+1) * f (y+(k+1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [show y + 1 + k = y + (k+1) by omega, pow_succ]
      ring
    have hC : (∑ k ∈ range (n+1), (n.choose (k+1) : ℚ) * w^(k+1) * f (y+(k+1))) =
        ∑ k ∈ range n, (n.choose (k+1) : ℚ) * w^(k+1) * f (y+(k+1)) := by
      rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    have hT : (∑ k ∈ range (n+1+1), ((n+1).choose k : ℚ) * w^k * f (y+k)) =
        (∑ k ∈ range (n+1), (n.choose k : ℚ) * w^(k+1) * f (y+(k+1))) +
        (∑ k ∈ range (n+1), (n.choose (k+1) : ℚ) * w^(k+1) * f (y+(k+1))) + f y := by
      rw [sum_range_succ']
      simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero]
    rw [hA, hB, hT, hC]
    ring

/-- The thermal bracket with the grid price. -/
def thermalGrid (q K j b c p l s y : ℕ) : ℚ :=
  Signed.mix (PhysicalSum.ChainRim.Temperature.sleepers (j+b-c) (q-c-(p+s)) (K+b-c+l-s))
    (gridPrice c) y

theorem thermal_le_grid (q K j b c p l s y : ℕ) :
    thermal q K j b c p l s y ≤ thermalGrid q K j b c p l s y := by
  unfold thermal thermalGrid
  refine mix_mono _ ?_ (price_le_grid c) y
  intro a ha
  simp only [PhysicalSum.ChainRim.Temperature.sleepers, PhysicalSum.ChainRim.Temperature.tiers,
    List.mem_append, List.mem_replicate] at ha
  rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp [PhysicalSum.ChainRim.unspentFee] <;> positivity

/-- Closed form: hot (1+8E)^t, medium (1+4E)^(k-t), low (1+E)^(n-k), where n = q-c-(p+s),
k = K+b-c+l-s and t = min k (j+b-c). -/
theorem thermalGrid_closed (q K j b c p l s y : ℕ) :
    thermalGrid q K j b c p l s y =
      ∑ a ∈ range (min (K+b-c+l-s) (j+b-c) + 1),
        ∑ e ∈ range (K+b-c+l-s - min (K+b-c+l-s) (j+b-c) + 1),
          ∑ g ∈ range (q-c-(p+s) - (K+b-c+l-s) + 1),
        ((min (K+b-c+l-s) (j+b-c)).choose a : ℚ) * (8/2048)^a *
          (((K+b-c+l-s - min (K+b-c+l-s) (j+b-c)).choose e : ℚ) * (4/2048)^e *
          (((q-c-(p+s) - (K+b-c+l-s)).choose g : ℚ) * (1/2048)^g * gridPrice c (y+a+e+g))) := by
  unfold thermalGrid
  simp only [PhysicalSum.ChainRim.Temperature.sleepers, PhysicalSum.ChainRim.Temperature.tiers,
    PhysicalSum.ChainRim.unspentFee, mix_append, mix_replicate, mul_sum, Nat.cast_ofNat,
    Nat.cast_one, add_assoc]
  all_goals refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
  all_goals ring

#print axioms tGrid_spec
#print axioms thermal_le_grid
#print axioms thermalGrid_closed

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
