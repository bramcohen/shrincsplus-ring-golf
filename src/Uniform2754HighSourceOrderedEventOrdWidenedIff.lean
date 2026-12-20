import Mathlib.Tactic.Linarith
/-!
The widened-tree chain exists iff `2 N + w >= 1025`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive; imports one Mathlib module only.
Same equation as `OrdWidenedChain`: `V = N * eps_a + X - Y - 1024 - e2 - w`, `eps_a = +-1`, `e2` in `{0, 1}`, `X < N + 2 w`, `Y < N`, chain iff `V = 2049 k`.
`widened_iff` : for `1 <= N <= 1024` and `1 <= w <= 512`: a chain exists iff `1025 <= 2 N + w`.  (`N = 2^(t2 - r1)`, `w = 2^(g-1)`: this is the exact onset, span 9 for every `g >= 1`;
the forward direction is the safe bound, the backward direction is the tight witness `eps_a = 1`, `e2 = 0`, `Y = 0`, `X = 1024 + w - N`.)
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem widened_iff {N w : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 1024) (hw1 : 1 ≤ w) (hw2 : w ≤ 512) :
    (∃ (X Y : ℕ) (ε e2 k : ℤ), X < N + 2 * w ∧ Y < N ∧ (ε = 1 ∨ ε = -1) ∧ (e2 = 0 ∨ e2 = 1) ∧
        (N : ℤ) * ε + X - Y - 1024 - e2 - w = 2049 * k) ↔ 1025 ≤ 2 * N + w := by
  constructor
  · rintro ⟨X, Y, ε, e2, k, hX, hY, hε, he2, h⟩
    rcases hε with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
  · intro h
    exact ⟨1024 + w - N, 0, 1, 0, 0, by omega, by omega, Or.inl rfl, Or.inl rfl, by
      have : N ≤ 1024 + w := by omega
      push_cast [Nat.cast_sub this]
      ring⟩

#print axioms widened_iff

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
