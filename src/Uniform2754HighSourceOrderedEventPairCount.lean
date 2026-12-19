import Uniform2754HighSourceOrderedEventGeo
/-!
Counting lemmas for the refined first-order bound (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Wb m = ceil(2^m / 2049)` as a rational.
* `sh_inj`, `sum_sh` : `sum_x g (sh x) = sum_x g x`.
* `Ipair m m' x x' = sum_y Wc m x y * Wc m' x' (sh y)` : the number of pairs of descent paths whose endpoints are partners.
* `Ipair_le_a` : `Ipair <= Wb m' * 2^m`;  `Ipair_le_b` : `Ipair <= Wb m * 2^m'`;  `Ipair_nonneg`.
* `PB s i i'` : the bound for the roots `rt i`, `rt i'` at date `s` (`0` below the geometric thresholds, else the minimum of the two counts).
* `Ipair_rt_le` : `i < s`, `i' < s` : `Ipair (s-(i+1)) (s-(i'+1)) (rt i) (rt i') <= PB s i i'`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def Wb (m : ℕ) : ℚ := (((2 ^ m + 2048) / 2049 : ℕ) : ℚ)

theorem Wb_nonneg (m : ℕ) : 0 ≤ Wb m := Nat.cast_nonneg _

theorem zc_inj {x y : Site} (h : zc x = zc y) : x = y := by
  unfold zc at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  exact Fin.ext h

theorem sh_inj : Function.Injective sh := by
  intro x y h
  apply zc_inj
  have h1 := congrArg zc h
  rw [sh_zc, sh_zc] at h1
  linear_combination h1

theorem sum_sh (g : Site → ℚ) : ∑ x, g (sh x) = ∑ x, g x :=
  Fintype.sum_bijective sh ((Finite.injective_iff_bijective).mp sh_inj) _ _ (fun x => rfl)

theorem sh_ne (x : Site) : sh x ≠ x := by
  intro h
  have h1 := congrArg zc h
  rw [sh_zc] at h1
  have h2 : (1024 : ZMod 2049) = 0 := by linear_combination h1
  revert h2
  decide

def Ipair (m m' : ℕ) (x x' : Site) : ℚ := ∑ y, Wc m x y * Wc m' x' (sh y)

theorem Ipair_nonneg (m m' : ℕ) (x x' : Site) : 0 ≤ Ipair m m' x x' :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Wc_nonneg _ _ _) (Wc_nonneg _ _ _)

theorem Ipair_le_a (m m' : ℕ) (x x' : Site) : Ipair m m' x x' ≤ Wb m' * 2 ^ m := by
  unfold Ipair
  calc ∑ y, Wc m x y * Wc m' x' (sh y) ≤ ∑ y, Wc m x y * Wb m' :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (Wc_le m' x' (sh y)) (Wc_nonneg _ _ _)
    _ = (∑ y, Wc m x y) * Wb m' := (Finset.sum_mul _ _ _).symm
    _ = Wb m' * 2 ^ m := by rw [Wc_sum]; ring

theorem Ipair_le_b (m m' : ℕ) (x x' : Site) : Ipair m m' x x' ≤ Wb m * 2 ^ m' := by
  unfold Ipair
  calc ∑ y, Wc m x y * Wc m' x' (sh y) ≤ ∑ y, Wb m * Wc m' x' (sh y) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (Wc_le m x y) (Wc_nonneg _ _ _)
    _ = Wb m * ∑ y, Wc m' x' (sh y) := (Finset.mul_sum _ _ _).symm
    _ = Wb m * 2 ^ m' := by rw [sum_sh (fun y => Wc m' x' y), Wc_sum]

/-- The pair bound for the roots `rt i`, `rt i'` at date `s`. -/
def PB (s i i' : ℕ) : ℚ :=
  if (i = i' ∧ s - (i + 1) ≤ 10) ∨ (i ≠ i' ∧ s - (i + 1) ≤ 9 ∧ s - (i' + 1) ≤ 9) then 0
  else min (Wb (s - (i' + 1)) * 2 ^ (s - (i + 1))) (Wb (s - (i + 1)) * 2 ^ (s - (i' + 1)))

section Geo2
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

include hp in
theorem Ipair_rt_le {s i i' : ℕ} (hi : i < s) (hi' : i' < s) :
    Ipair (s - (i + 1)) (s - (i' + 1)) (rt path bit i) (rt path bit i') ≤ PB s i i' := by
  unfold PB
  by_cases hz : (i = i' ∧ s - (i + 1) ≤ 10) ∨ (i ≠ i' ∧ s - (i + 1) ≤ 9 ∧ s - (i' + 1) ≤ 9)
  · rw [if_pos hz]
    unfold Ipair
    rcases hz with ⟨rfl, hm⟩ | ⟨hne, h1, h2⟩
    · exact le_of_eq (Finset.sum_eq_zero fun y _ => Wc_pair_same_zero hm _ y)
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
        have hD : (s - (i' + 1)) + (i' - i) ≤ 9 := by omega
        have := (Wc_pair_cross_zero path bit hp hlt hD y).1
        have e : s - (i + 1) = (s - (i' + 1)) + (i' - i) := by omega
        rw [e]
        exact this
      · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
        have hD : (s - (i + 1)) + (i - i') ≤ 9 := by omega
        have := (Wc_pair_cross_zero path bit hp hgt hD y).2
        have e : s - (i' + 1) = (s - (i + 1)) + (i - i') := by omega
        rw [e]
        exact this
  · rw [if_neg hz]
    exact le_min (Ipair_le_a _ _ _ _) (Ipair_le_b _ _ _ _)

end Geo2

#print axioms sum_sh
#print axioms Ipair_rt_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
