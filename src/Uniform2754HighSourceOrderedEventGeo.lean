import Uniform2754HighSourceOrderedEventRowOk
/-!
The root geometry (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

Model: `path a` is the target path at date `a`, `path (a+1) = step (path a) (bit a)`, and the root of date `a + 1` is the sibling
`rt a = step (path a) (not (bit a))` of `path (a + 1)`.  Everything is done in `ZMod 2049` (`zc x` is the residue of the site `x`).
* `Wc_pair_same_zero` : `m <= 10` : no two descendants of one site at depth `m` are partners (differ by 1024): `Wc m y x * Wc m y (sh x) = 0`.
* `Wc_rt_rt_zero` : `a < b`, `b - a <= 10` : the root `rt b` is not a descendant of `rt a` at depth `b - a`: `Wc (b - a) (rt a) (rt b) = 0`.
* `Wc_pair_cross_zero` : `a < b`, `D' + (b - a) <= 9` : no site of the tree of `rt a` (depth `D' + (b - a)`) is the partner of a site of the tree of `rt b` (depth `D'`), in either order.
(The trees all lie in one interval of length `2^(D'+(b-a)+1) <= 1024`.)
Rules used: congruences by casts to `ZMod 2049` and `Nat`/`Int` bounds, omega only on small bounded integers, no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The residue of a site. -/
def zc (x : Site) : ZMod 2049 := (x.val : ZMod 2049)

theorem step_zc (x : Site) (b : Bool) : zc (step x b) = 2 * zc x + (b.toNat : ZMod 2049) := by
  show ((((2 * x.val + b.toNat) % 2049 : ℕ)) : ZMod 2049) = 2 * (x.val : ZMod 2049) + (b.toNat : ZMod 2049)
  rw [ZMod.natCast_mod]
  push_cast
  ring

theorem sh_zc (x : Site) : zc (sh x) = zc x + 1024 := by
  show ((((x.val + 1024) % 2049 : ℕ)) : ZMod 2049) = (x.val : ZMod 2049) + 1024
  rw [ZMod.natCast_mod]
  push_cast
  ring

theorem zc_eq_of {m : ℕ} {x c : Site} {u : ℕ} (h : (2 ^ m * x.val + u) % 2049 = c.val) :
    (2 : ZMod 2049) ^ m * zc x + (u : ZMod 2049) = zc c := by
  have h1 := congrArg (Nat.cast : ℕ → ZMod 2049) h
  rw [ZMod.natCast_mod] at h1
  push_cast at h1
  exact h1

theorem Wc_exists {m : ℕ} {x c : Site} (h : Wc m x c ≠ 0) :
    ∃ u, u < 2 ^ m ∧ (2 ^ m * x.val + u) % 2049 = c.val := by
  by_contra hne
  push_neg at hne
  apply h
  unfold Wc
  exact Finset.sum_eq_zero fun u hu => by rw [if_neg (hne u (Finset.mem_range.mp hu))]

theorem Wc_pair_same_zero {m : ℕ} (hm : m ≤ 10) (y x : Site) : Wc m y x * Wc m y (sh x) = 0 := by
  by_contra hprod
  have h1 : Wc m y x ≠ 0 := left_ne_zero_of_mul hprod
  have h2 : Wc m y (sh x) ≠ 0 := right_ne_zero_of_mul hprod
  obtain ⟨u, hu, e1⟩ := Wc_exists h1
  obtain ⟨u', hu', e2⟩ := Wc_exists h2
  have z1 := zc_eq_of e1
  have z2 := zc_eq_of e2
  rw [sh_zc] at z2
  have key : ((((u' : ℤ) - u - 1024 : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination z2 - z1
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  have hN : 2 ^ m ≤ 1024 :=
    (Nat.pow_le_pow_right (by norm_num) hm).trans (by norm_num)
  have hu1 : u < 1024 := lt_of_lt_of_le hu hN
  have hu1' : u' < 1024 := lt_of_lt_of_le hu' hN
  omega

section Geo
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

/-- The root of date `a + 1`: the sibling of `path (a + 1)`. -/
def rt (a : ℕ) : Site := step (path a) (!bit a)

include hp in
theorem path_zc (a : ℕ) : ∀ k, ∃ d : ℕ, d < 2 ^ k ∧ zc (path (a + k)) = 2 ^ k * zc (path a) + d := by
  intro k
  induction k with
  | zero => exact ⟨0, by norm_num, by simp⟩
  | succ k ih =>
    obtain ⟨d, hd, e⟩ := ih
    refine ⟨2 * d + (bit (a + k)).toNat, ?_, ?_⟩
    · have : (bit (a + k)).toNat ≤ 1 := by cases bit (a + k) <;> simp
      rw [pow_succ]
      omega
    · rw [show a + (k + 1) = (a + k) + 1 by ring, hp, step_zc, e]
      push_cast
      ring

include hp in
theorem rt_zc (a : ℕ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ zc (rt path bit a) = zc (path (a + 1)) + (ε : ZMod 2049) := by
  have h1 := step_zc (path a) (!bit a)
  have h2 := step_zc (path a) (bit a)
  show ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ zc (step (path a) (!bit a)) = zc (path (a + 1)) + (ε : ZMod 2049)
  rw [hp a, h1, h2]
  cases hb : bit a
  · refine ⟨1, Or.inl rfl, ?_⟩
    simp
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simp

include hp in
theorem rt_later {a b : ℕ} (hab : a < b) :
    ∃ e : ℕ, e < 2 ^ (b - a) ∧ zc (rt path bit b) = 2 ^ (b - a) * zc (path (a + 1)) + e := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - a - 1, by omega⟩
  obtain ⟨d, hd, e⟩ := path_zc path bit hp (a + 1) k
  have hba : a + 1 + k - a = k + 1 := by omega
  refine ⟨2 * d + (!bit (a + 1 + k)).toNat, ?_, ?_⟩
  · have : (!bit (a + 1 + k)).toNat ≤ 1 := by cases bit (a + 1 + k) <;> simp
    rw [hba, pow_succ]
    omega
  · rw [hba]
    show zc (step (path (a + 1 + k)) (!bit (a + 1 + k))) = _
    rw [step_zc, e]
    push_cast
    ring

include hp in
theorem Wc_rt_rt_zero {a b : ℕ} (hab : a < b) (hm : b - a ≤ 10) :
    Wc (b - a) (rt path bit a) (rt path bit b) = 0 := by
  by_contra h
  obtain ⟨u, hu, e1⟩ := Wc_exists h
  have z := zc_eq_of e1
  obtain ⟨e, he, hrb⟩ := rt_later path bit hp hab
  obtain ⟨ε, hε, hra⟩ := rt_zc path bit hp a
  rw [hra, hrb] at z
  have key : ((((2 : ℤ) ^ (b - a) * ε + u - e : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination z
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  have hN : 2 ^ (b - a) ≤ 1024 :=
    (Nat.pow_le_pow_right (by norm_num) hm).trans (by norm_num)
  have hu1 : (u : ℤ) < 2 ^ (b - a) := by exact_mod_cast hu
  have he1 : (e : ℤ) < 2 ^ (b - a) := by exact_mod_cast he
  have hN' : ((2 : ℤ) ^ (b - a)) ≤ 1024 := by exact_mod_cast hN
  have hN0 : (1 : ℤ) ≤ 2 ^ (b - a) := one_le_pow₀ (by norm_num)
  generalize ((2 : ℤ) ^ (b - a)) = N at *
  rcases hε with rfl | rfl <;> omega

include hp in
theorem Wc_pair_cross_zero {a b D' : ℕ} (hab : a < b) (hD : D' + (b - a) ≤ 9) (x : Site) :
    Wc (D' + (b - a)) (rt path bit a) x * Wc D' (rt path bit b) (sh x) = 0 ∧
    Wc D' (rt path bit b) x * Wc (D' + (b - a)) (rt path bit a) (sh x) = 0 := by
  obtain ⟨e, he, hrb⟩ := rt_later path bit hp hab
  obtain ⟨ε, hε, hra⟩ := rt_zc path bit hp a
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ D' * 2 ^ (b - a) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ D' * e := ⟨_, rfl⟩
  have hNle : N ≤ 512 := by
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
    have h2 : Wc D' (rt path bit b) (sh x) ≠ 0 := right_ne_zero_of_mul hprod
    obtain ⟨u, hu, e1⟩ := Wc_exists h1
    obtain ⟨u', hu', e2⟩ := Wc_exists h2
    have z1 := zc_eq_of e1
    have z2 := zc_eq_of e2
    rw [sh_zc, hrb] at z2
    rw [hra, pow_add] at z1
    have key : ((((q : ℤ) + u' - N * ε - u - 1024 : ℤ)) : ZMod 2049) = 0 := by
      push_cast
      linear_combination hqz - (ε : ZMod 2049) * hNz + z2 - z1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
    have hqq := hqN u' hu'
    have huN : u < N := by rw [← hpw]; exact hu
    have hq0 : (0 : ℕ) ≤ q := Nat.zero_le _
    rcases hε with rfl | rfl <;> omega
  · by_contra hprod
    have h1 : Wc D' (rt path bit b) x ≠ 0 := left_ne_zero_of_mul hprod
    have h2 : Wc (D' + (b - a)) (rt path bit a) (sh x) ≠ 0 := right_ne_zero_of_mul hprod
    obtain ⟨u', hu', e1⟩ := Wc_exists h1
    obtain ⟨u, hu, e2⟩ := Wc_exists h2
    have z1 := zc_eq_of e1
    have z2 := zc_eq_of e2
    rw [sh_zc, hra, pow_add] at z2
    rw [hrb] at z1
    have key : ((((N : ℤ) * ε + u - q - u' - 1024 : ℤ)) : ZMod 2049) = 0 := by
      push_cast
      linear_combination (ε : ZMod 2049) * hNz - hqz + z2 - z1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
    have hqq := hqN u' hu'
    have huN : u < N := by rw [← hpw]; exact hu
    rcases hε with rfl | rfl <;> omega

end Geo

#print axioms Wc_pair_same_zero
#print axioms Wc_rt_rt_zero
#print axioms Wc_pair_cross_zero
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
