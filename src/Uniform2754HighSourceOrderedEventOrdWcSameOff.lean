import Uniform2754HighSourceOrderedEventGeo
/-!
Offset version of `Wc_pair_same_zero`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports Geo only.
`Wc_pair_same_off` : `m <= 9`, `delta` an integer with `-1 <= delta <= 1`, `zc c = zc x + 1024 + delta`: no two descendants `x`, `c` of one site `y` at depth `m`
are partners shifted by `delta`.  (`Wc_pair_same_zero` is `delta = 0` with `m <= 10`; with an offset the first possible coincidence is at depth 10, `delta = -1`: difference 1023.)
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem Wc_pair_same_off {m : ℕ} (hm : m ≤ 9) (δ : ℤ) (hδ1 : -1 ≤ δ) (hδ2 : δ ≤ 1)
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
  have hN : 2 ^ m ≤ 512 :=
    (Nat.pow_le_pow_right (by norm_num) hm).trans (by norm_num)
  have hu1 : u < 512 := lt_of_lt_of_le hu hN
  have hu1' : u' < 512 := lt_of_lt_of_le hu' hN
  omega

#print axioms Wc_pair_same_off

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
