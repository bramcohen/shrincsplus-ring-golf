import Uniform2754HighSourceOrderedEventGeo
/-!
General-offset version of `Wc_pair_same_off`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports Geo only.
`Wc_pair_same_gen` : any integer offset `delta` with `N + delta <= 1024` and `N - delta <= 1024` (`N = 2^m`, i.e. `N + |delta| <= 1024`), `zc c = zc x + 1024 + delta`:
no two descendants `x`, `c` of one site `y` at depth `m` are partners shifted by `delta`.  `delta = 0`, `m <= 10` is `Wc_pair_same_zero`; `|delta| <= 1`, `m <= 9` is `Wc_pair_same_off`;
the shift `delta = -256` (`g = 9`) is covered for `m <= 9`.
Proof: `u, u' < N`, so `u' - u - 1024 - delta` lies strictly between `-2049` and `0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem Wc_pair_same_gen {m : ℕ} (δ : ℤ)
    (hδ1 : (2 : ℤ) ^ m + δ ≤ 1024) (hδ2 : (2 : ℤ) ^ m - δ ≤ 1024)
    (y x c : Site) (hc : zc c = zc x + 1024 + (δ : ZMod 2049)) :
    Wc m y x * Wc m y c = 0 := by
  by_contra hprod
  have h1 : Wc m y x ≠ 0 := left_ne_zero_of_mul hprod
  have h2 : Wc m y c ≠ 0 := right_ne_zero_of_mul hprod
  obtain ⟨u, hu, e1⟩ := Wc_exists h1
  obtain ⟨u', hu', e2⟩ := Wc_exists h2
  have z1 := zc_eq_of e1
  have z2 := zc_eq_of e2
  rw [hc] at z2
  have key : ((((u' : ℤ) - u - 1024 - δ : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination z2 - z1
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  have hu1 : (u : ℤ) < 2 ^ m := by exact_mod_cast hu
  have hu1' : (u' : ℤ) < 2 ^ m := by exact_mod_cast hu'
  have hN0 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  generalize ((2 : ℤ) ^ m) = N at *
  omega

#print axioms Wc_pair_same_gen

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
