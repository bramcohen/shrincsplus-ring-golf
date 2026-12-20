import Mathlib.Tactic.Linarith
/-!
The UNWIDENED chain exists iff `1025 <= 2 N`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive; imports one Mathlib module only.
Plain trees (no pin widening, i.e. `w = 0`): `V = N * eps_a + X - Y - 1024 - e2 = 2049 k` with `eps_a = +-1`, `e2` in `{0, 1}`, `X < N`, `Y < N`.
`plain_iff` : for `1 <= N <= 1024`: a solution exists iff `1025 <= 2 N`, i.e. `N = 1024` for a power of two: span 10.
Together with `widened_iff` (`w >= 1`: span 9) this says the pin widening costs exactly ONE day: the plain-tree geometry of `Wc_pair_cross_zero` (span <= 9 safe, with `|delta| <= 1` span <= 8 safe via `Wc_pair_cross_off`)
versus the widened tree of rabatelr-1 (span <= 8 safe).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem plain_iff {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 1024) :
    (∃ (X Y : ℕ) (ε e2 k : ℤ), X < N ∧ Y < N ∧ (ε = 1 ∨ ε = -1) ∧ (e2 = 0 ∨ e2 = 1) ∧
        (N : ℤ) * ε + X - Y - 1024 - e2 = 2049 * k) ↔ 1025 ≤ 2 * N := by
  constructor
  · rintro ⟨X, Y, ε, e2, k, hX, hY, hε, he2, h⟩
    rcases hε with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
  · intro h
    have h1 : 1 ≤ N := hN1
    have h3 : 1025 ≤ 2 * N := h
    exact ⟨N - 1, 2 * N - 1025, 1, 0, 0, by omega, by omega, Or.inl rfl, Or.inl rfl, by
      push_cast [Nat.cast_sub h1, Nat.cast_sub h3]
      ring⟩

#print axioms plain_iff

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
