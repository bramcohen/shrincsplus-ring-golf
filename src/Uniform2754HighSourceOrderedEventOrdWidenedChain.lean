import Mathlib.Tactic.Linarith
/-!
Exact arithmetic of the widened-tree chain.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive; imports one Mathlib module only.
Setting (rabatelr-1's item (3), reduced): `N = 2^(t2 - r1)`, `w = 2^(g-1)`, so `2^g = 2 w`.  The chain equation after the cancellation of the common path term is
`V = N * eps_a + X - Y - 1024 - eps2 - w` with `eps_a = +-1`, `eps2` in `{0, 1}`, `X` in `[0, N + 2 w)` (the widened tree: every value of `2^g (o1 + eps) + e`) and `Y` in `[0, N)`
(every value of `2^j2 e_b + o2`); a chain is `V = 2049 k`.
`widened_safe` : `N <= 256` and `1 <= w <= 256`: no solution (span `<= 8`, any `g <= 9`).
`widened_tight` : `N = 512` (span 9) and `1 <= w <= 256`: there IS a solution (`eps_a = 1`, `eps2 = 0`, `Y = 0`, `X = 512 + w`), for every `g >= 1`.
So the chain onset is exactly span 9 whatever `g`, and the widening does not move it.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem widened_safe {N w X Y : ℕ} (hN : N ≤ 256) (hw1 : 1 ≤ w) (hw2 : w ≤ 256)
    (hX : X < N + 2 * w) (hY : Y < N) (ε e2 k : ℤ) (hε : ε = 1 ∨ ε = -1) (he2 : e2 = 0 ∨ e2 = 1) :
    (N : ℤ) * ε + X - Y - 1024 - e2 - w ≠ 2049 * k := by
  intro h
  rcases hε with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega

theorem widened_tight {w : ℕ} (hw1 : 1 ≤ w) (hw2 : w ≤ 256) :
    ∃ X Y : ℕ, X < 512 + 2 * w ∧ Y < 512 ∧
      ((512 : ℕ) : ℤ) * 1 + X - Y - 1024 - 0 - w = 2049 * 0 :=
  ⟨512 + w, 0, by omega, by norm_num, by push_cast; ring⟩

#print axioms widened_safe
#print axioms widened_tight

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
