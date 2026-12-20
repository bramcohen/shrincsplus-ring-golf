import Uniform2754HighSourceOrderedEventGeo
/-!
When the root of date `b` touches the tree of the root of date `a`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports Geo only.
Let `N = 2^(b-a)`.  The tree of `rt a` at depth `b - a` is the residue interval `N * zc (rt a) + [0, N)`.
`rt_neighbour_cases` : `a < b` gives `e < N` and `eps = +-1` with `zc (rt a) = zc (path (a+1)) + eps` and `zc (rt b) = N * zc (path (a+1)) + e`.
`rt_neighbour_left`  : if `eps = 1` and `e = N - 1` then `zc (rt b) + 1 = N * zc (rt a)` (the root of date `b` is the site just BELOW the tree of `rt a`).
`rt_neighbour_right` : if `eps = -1` and `e = 0` then `zc (rt b) = N * zc (rt a) + N` (just ABOVE the tree).
These are the only two ways a root offset of `+-1` makes `rt b` meet the tree of `rt a` at any span; they explain why `Wc_rt_rt_zero` has no offset form (the offset case is a path-bit condition, not an interval-length bound).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

section Geo
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

include hp in
theorem rt_neighbour_cases {a b : ℕ} (hab : a < b) :
    ∃ (e : ℕ) (ε : ℤ), e < 2 ^ (b - a) ∧ (ε = 1 ∨ ε = -1) ∧
      zc (rt path bit a) = zc (path (a + 1)) + (ε : ZMod 2049) ∧
      zc (rt path bit b) = 2 ^ (b - a) * zc (path (a + 1)) + (e : ZMod 2049) := by
  obtain ⟨e, he, hrb⟩ := rt_later path bit hp hab
  obtain ⟨ε, hε, hra⟩ := rt_zc path bit hp a
  exact ⟨e, ε, he, hε, hra, hrb⟩

theorem rt_neighbour_left {N e : ℕ} {ra rb p : ZMod 2049} (hN : 1 ≤ N)
    (hra : ra = p + 1) (hrb : rb = (N : ZMod 2049) * p + (e : ZMod 2049)) (he : e = N - 1) :
    rb + 1 = (N : ZMod 2049) * ra := by
  subst he
  rw [hrb, hra]
  have : ((N - 1 : ℕ) : ZMod 2049) = (N : ZMod 2049) - 1 := by
    rw [Nat.cast_sub hN]; simp
  rw [this]
  ring

theorem rt_neighbour_right {N e : ℕ} {ra rb p : ZMod 2049}
    (hra : ra = p + (-1 : ℤ)) (hrb : rb = (N : ZMod 2049) * p + (e : ZMod 2049)) (he : e = 0) :
    rb = (N : ZMod 2049) * ra + N := by
  subst he
  rw [hrb, hra]
  push_cast
  ring

#print axioms rt_neighbour_cases
#print axioms rt_neighbour_left
#print axioms rt_neighbour_right

end Geo
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
