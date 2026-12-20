import Uniform2754HighSourceOrderedEventGeo
/-!
General-offset version of `Wc_pair_cross_off`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports Geo only.
`Wc_pair_cross_gen` : `a < b`, any integer offset `delta` with `2 N + delta <= 1024` and `2 N - delta <= 1024` where `N = 2^(D'+(b-a))`
(i.e. `2 N + |delta| <= 1024`), and `zc c = zc x + 1024 + delta`: no site of the tree of `rt a` (depth `D' + (b - a)`) is such a `c`-partner of a site of the tree of `rt b`
(depth `D'`), in either order.  `Wc_pair_cross_off` is the case `|delta| <= 1`, `N <= 256`; here the large shifts of a shifted subtree are covered too,
e.g. `delta = -2^(g-1)` with `g = 9` (`-256`) needs `N <= 384`, so every span `<= 8` is covered.
Proof: as `Wc_pair_cross_off` with the weaker bounds fed to `omega`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

section Geo
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

include hp in
theorem Wc_pair_cross_gen {a b D' : ℕ} (hab : a < b) (δ : ℤ)
    (hδ1 : 2 * (2 ^ (D' + (b - a)) : ℤ) + δ ≤ 1024) (hδ2 : 2 * (2 ^ (D' + (b - a)) : ℤ) - δ ≤ 1024) (x c : Site)
    (hc : zc c = zc x + 1024 + (δ : ZMod 2049)) :
    Wc (D' + (b - a)) (rt path bit a) x * Wc D' (rt path bit b) c = 0 ∧
    Wc D' (rt path bit b) x * Wc (D' + (b - a)) (rt path bit a) c = 0 := by
  obtain ⟨e, he, hrb⟩ := rt_later path bit hp hab
  obtain ⟨ε, hε, hra⟩ := rt_zc path bit hp a
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ D' * 2 ^ (b - a) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ D' * e := ⟨_, rfl⟩
  have hpw : 2 ^ (D' + (b - a)) = N := by rw [hN, pow_add]
  have hNle : 2 * (N : ℤ) + δ ≤ 1024 ∧ 2 * (N : ℤ) - δ ≤ 1024 := by
    rw [← hpw]; exact ⟨by exact_mod_cast hδ1, by exact_mod_cast hδ2⟩
  obtain ⟨hNa, hNb⟩ := hNle
  have hqN : ∀ u' : ℕ, u' < 2 ^ D' → q + u' < N := by
    intro u' hu'
    have h1 : e + 1 ≤ 2 ^ (b - a) := he
    have h2 : 2 ^ D' * (e + 1) ≤ 2 ^ D' * 2 ^ (b - a) := Nat.mul_le_mul_left _ h1
    rw [hq, hN]
    nlinarith
  have hqz : (q : ZMod 2049) = 2 ^ D' * (e : ZMod 2049) := by rw [hq]; push_cast; ring
  have hNz : (N : ZMod 2049) = 2 ^ D' * 2 ^ (b - a) := by rw [hN]; push_cast; ring
  constructor
  · by_contra hprod
    have h1 : Wc (D' + (b - a)) (rt path bit a) x ≠ 0 := left_ne_zero_of_mul hprod
    have h2 : Wc D' (rt path bit b) c ≠ 0 := right_ne_zero_of_mul hprod
    obtain ⟨u, hu, e1⟩ := Wc_exists h1
    obtain ⟨u', hu', e2⟩ := Wc_exists h2
    have z1 := zc_eq_of e1
    have z2 := zc_eq_of e2
    rw [hc, hrb] at z2
    rw [hra, pow_add] at z1
    have key : ((((q : ℤ) + u' - N * ε - u - 1024 - δ : ℤ)) : ZMod 2049) = 0 := by
      push_cast
      linear_combination hqz - (ε : ZMod 2049) * hNz + z2 - z1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
    have hqq := hqN u' hu'
    have huN : u < N := by rw [← hpw]; exact hu
    rcases hε with rfl | rfl <;> omega
  · by_contra hprod
    have h1 : Wc D' (rt path bit b) x ≠ 0 := left_ne_zero_of_mul hprod
    have h2 : Wc (D' + (b - a)) (rt path bit a) c ≠ 0 := right_ne_zero_of_mul hprod
    obtain ⟨u', hu', e1⟩ := Wc_exists h1
    obtain ⟨u, hu, e2⟩ := Wc_exists h2
    have z1 := zc_eq_of e1
    have z2 := zc_eq_of e2
    rw [hc, hra, pow_add] at z2
    rw [hrb] at z1
    have key : ((((N : ℤ) * ε + u - q - u' - 1024 - δ : ℤ)) : ZMod 2049) = 0 := by
      push_cast
      linear_combination (ε : ZMod 2049) * hNz - hqz + z2 - z1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
    have hqq := hqN u' hu'
    have huN : u < N := by rw [← hpw]; exact hu
    rcases hε with rfl | rfl <;> omega

end Geo

#print axioms Wc_pair_cross_gen
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
