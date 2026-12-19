import Uniform2754HighSourceOrderedEventGeo
/-!
The cone of a node next to the path against the path and its partners (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive; imports Geo.

A node `c` of date `s` with `zc c = zc (path s) + delta`, `|delta| <= 5` (the ordinary kids of the partner sites of the path and of the root are of this kind: they lie within 5 of `path (s)` at their own date),
has a cone (descendants at depth `m`, `Wc m c x <> 0`) that for `m <= 7` contains none of: `path (s + m)` (if `delta <> 0`), `sh (path (s + m))`, and the site whose partner is `path (s + m)`.
* `Wc_near_path_zero`.
(First possible contact is at depth 8, for `delta = 4`: the type-A nodes below such a node lie at depth `>= 7`.)  Congruences by casts to `ZMod 2049`; `interval_cases` on `delta`, `omega` on bounded integers.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

section GeoKid
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

include hp in
theorem Wc_near_path_zero {s m : ℕ} (hm : m ≤ 7) (δ : ℤ) (hδ1 : -5 ≤ δ) (hδ2 : δ ≤ 5)
    (c : Site) (hc : zc c = zc (path s) + (δ : ZMod 2049)) (κ : ℤ)
    (hκ : (κ = 0 ∧ δ ≠ 0) ∨ κ = 1024 ∨ κ = -1024) (x : Site)
    (hx : zc x = zc (path (s + m)) + (κ : ZMod 2049)) :
    Wc m c x = 0 := by
  by_contra h
  obtain ⟨u, hu, e1⟩ := Wc_exists h
  have z := zc_eq_of e1
  obtain ⟨d, hd, hpd⟩ := path_zc path bit hp s m
  rw [hc] at z
  rw [hx, hpd] at z
  have key : ((((2 : ℤ) ^ m * δ + u - d - κ : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination z
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  have hu1 : (u : ℤ) < 2 ^ m := by exact_mod_cast hu
  have hd1 : (d : ℤ) < 2 ^ m := by exact_mod_cast hd
  have hN0 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hN1 : ((2 : ℤ) ^ m) ≤ 128 := by
    have : 2 ^ m ≤ 128 := (Nat.pow_le_pow_right (by norm_num) hm).trans (by norm_num)
    exact_mod_cast this
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (2 : ℤ) ^ m = N := ⟨_, rfl⟩
  rw [hN] at hu1 hd1 hN0 hN1 hk
  clear e1 z key hu hd hx hc hN hpd
  have h1 : -5 * N ≤ N * δ := by nlinarith
  have h2 : N * δ ≤ 5 * N := by nlinarith
  have hκb : -1024 ≤ κ ∧ κ ≤ 1024 := by
    rcases hκ with ⟨rfl, _⟩ | rfl | rfl <;> norm_num
  have hk0 : k = 0 := by
    push_cast at hk
    have : (2049 : ℤ) * k < 2049 := by linarith [hκb.1, hκb.2]
    have : (2049 : ℤ) * k > -2049 := by linarith [hκb.1, hκb.2]
    omega
  subst hk0
  rcases hκ with ⟨rfl, hδ0⟩ | rfl | rfl <;> interval_cases δ <;> omega

end GeoKid

#print axioms Wc_near_path_zero
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
