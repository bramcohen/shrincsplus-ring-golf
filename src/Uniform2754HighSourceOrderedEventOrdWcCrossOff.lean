import Uniform2754HighSourceOrderedEventGeo
/-!
Offset version of `Wc_pair_cross_zero`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports Geo only.
`Wc_pair_cross_off` : `a < b`, `D' + (b - a) <= 8`, `delta` an integer with `-1 <= delta <= 1`, and `c` a site with `zc c = zc x + 1024 + delta`
(a partner of `x` moved by the outside-parent offset `delta`): no site of the tree of `rt a` (depth `D' + (b - a)`) is such a `c`-partner of a site of the tree of `rt b`
(depth `D'`), in either order.
The bound `8` (not `9`) is what makes every offset `|delta| <= 1` safe: the two trees fit in an interval of length `2^(D'+(b-a)+1) <= 512`, far from `2049`.
At `D' + (b - a) = 9` and `delta = -1` the same arithmetic does have a solution (the interval has length exactly 1024), which is the span-9 chain measured by rabatelr-1.
Proof: as `Wc_pair_cross_zero`, with `delta` carried through `key` and `omega`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

section Geo
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

include hp in
theorem Wc_pair_cross_off {a b D' : ℕ} (hab : a < b) (hD : D' + (b - a) ≤ 8)
    (δ : ℤ) (hδ1 : -1 ≤ δ) (hδ2 : δ ≤ 1) (x c : Site)
    (hc : zc c = zc x + 1024 + (δ : ZMod 2049)) :
    Wc (D' + (b - a)) (rt path bit a) x * Wc D' (rt path bit b) c = 0 ∧
    Wc D' (rt path bit b) x * Wc (D' + (b - a)) (rt path bit a) c = 0 := by
  obtain ⟨e, he, hrb⟩ := rt_later path bit hp hab
  obtain ⟨ε, hε, hra⟩ := rt_zc path bit hp a
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ D' * 2 ^ (b - a) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ D' * e := ⟨_, rfl⟩
  have hNle : N ≤ 256 := by
    rw [hN, ← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) hD).trans (by norm_num)
  have hpw : 2 ^ (D' + (b - a)) = N := by rw [hN, pow_add]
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

#print axioms Wc_pair_cross_off
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
