import Uniform2754HighSourceOrderedEventGeo
/-!
The root cone against the path and its partners (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive; imports Geo.

Setting of Geo: `path (a+1) = step (path a) (bit a)`, `rt a = step (path a) (not (bit a))` is the root of date `a + 1`.  The cone of `rt a` at depth `m`
(date `a + 1 + m`) is the set of sites `c` with `Wc m (rt a) c <> 0`.  The cone and the path node `path (a + 1 + m)` lie in one interval of length `2^(m+1)`.
* `Wc_rt_path_offset` : if `zc c = zc (path (a+1+m)) + delta` with `delta = 0` (and `m <= 10`) or `delta = +-1024` (and `m <= 9`) then `Wc m (rt a) c = 0`.
* `Wc_rt_path_zero` (`m <= 10`) : the cone of a root never contains the path node of the same date.
* `Wc_rt_path_sh_zero` (`m <= 9`) : nor the partner `sh (path ..)`.
* `Wc_rt_path_unsh_zero` (`m <= 9`) : nor a site whose partner is the path node.
(At `m = 10` the cone does reach the partner of the path: that is the entry into the special set.)  Congruences by casts to `ZMod 2049`, `omega` only on bounded integers.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

section GeoPath
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

include hp in
theorem Wc_rt_path_offset {a m : ℕ} (hm : m ≤ 10) (δ : ℤ)
    (hδ : δ = 0 ∨ (m ≤ 9 ∧ (δ = 1024 ∨ δ = -1024))) (c : Site)
    (hc : zc c = zc (path (a + 1 + m)) + (δ : ZMod 2049)) :
    Wc m (rt path bit a) c = 0 := by
  by_contra h
  obtain ⟨u, hu, e1⟩ := Wc_exists h
  have z := zc_eq_of e1
  obtain ⟨d, hd, hpd⟩ := path_zc path bit hp (a + 1) m
  obtain ⟨ε, hε, hra⟩ := rt_zc path bit hp a
  rw [hra] at z
  rw [hc, hpd] at z
  have key : ((((2 : ℤ) ^ m * ε + u - d - δ : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination z
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  have hu1 : (u : ℤ) < 2 ^ m := by exact_mod_cast hu
  have hd1 : (d : ℤ) < 2 ^ m := by exact_mod_cast hd
  have hN0 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hN1 : ((2 : ℤ) ^ m) ≤ 1024 := by
    have : 2 ^ m ≤ 1024 := (Nat.pow_le_pow_right (by norm_num) hm).trans (by norm_num)
    exact_mod_cast this
  rcases hδ with rfl | ⟨hm9, rfl | rfl⟩
  · generalize ((2 : ℤ) ^ m) = N at *
    rcases hε with rfl | rfl <;> omega
  · have hN2 : ((2 : ℤ) ^ m) ≤ 512 := by
      have : 2 ^ m ≤ 512 := (Nat.pow_le_pow_right (by norm_num) hm9).trans (by norm_num)
      exact_mod_cast this
    generalize ((2 : ℤ) ^ m) = N at *
    rcases hε with rfl | rfl <;> omega
  · have hN2 : ((2 : ℤ) ^ m) ≤ 512 := by
      have : 2 ^ m ≤ 512 := (Nat.pow_le_pow_right (by norm_num) hm9).trans (by norm_num)
      exact_mod_cast this
    generalize ((2 : ℤ) ^ m) = N at *
    rcases hε with rfl | rfl <;> omega

include hp in
theorem Wc_rt_path_zero {a m : ℕ} (hm : m ≤ 10) :
    Wc m (rt path bit a) (path (a + 1 + m)) = 0 :=
  Wc_rt_path_offset path bit hp hm 0 (Or.inl rfl) _ (by simp)

include hp in
theorem Wc_rt_path_sh_zero {a m : ℕ} (hm : m ≤ 9) :
    Wc m (rt path bit a) (sh (path (a + 1 + m))) = 0 :=
  Wc_rt_path_offset path bit hp (by omega) 1024 (Or.inr ⟨hm, Or.inl rfl⟩) _ (by simp [sh_zc])

include hp in
theorem Wc_rt_path_unsh_zero {a m : ℕ} (hm : m ≤ 9) (x : Site) (hx : sh x = path (a + 1 + m)) :
    Wc m (rt path bit a) x = 0 := by
  refine Wc_rt_path_offset path bit hp (by omega) (-1024) (Or.inr ⟨hm, Or.inr rfl⟩) x ?_
  have h := congrArg zc hx
  rw [sh_zc] at h
  push_cast
  linear_combination h

end GeoPath

#print axioms Wc_rt_path_offset
#print axioms Wc_rt_path_zero
#print axioms Wc_rt_path_unsh_zero
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
