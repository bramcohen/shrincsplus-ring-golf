import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
/-!
Tightness of the span bound in `Wc_pair_cross_off`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive; imports two Mathlib modules only.
The congruence of `Wc_pair_cross_off`, in the `epsilon = -1` branch, reads `q + u' - N * eps - u - 1024 - delta = 2049 * k` with `q + u' < N` and `u < N`.
`cross_tight` : for `N = 512` (i.e. `D' + (b - a) = 9`), `eps = -1`, `delta = -1` it HAS a solution (`q + u' = 511`, `u = 0`, `k = 0`), so the hypothesis `D' + (b - a) <= 8` of
`Wc_pair_cross_off` cannot be replaced by `<= 9`: the first chain with an outside-parent offset is at span 9 (rabatelr-1's measurement).
`cross_safe_256` : the same congruence has NO solution for `N <= 256` (any `eps = +-1`, `|delta| <= 1`), the arithmetic content of `Wc_pair_cross_off`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem cross_tight :
    ∃ q u' u : ℕ, q + u' < 512 ∧ u < 512 ∧
      ((q : ℤ) + u' - 512 * (-1) - u - 1024 - (-1) : ℤ) = 2049 * 0 :=
  ⟨511, 0, 0, by norm_num, by norm_num, by norm_num⟩

theorem cross_safe_256 {N q u' u : ℕ} (hN : N ≤ 256) (hq : q + u' < N) (hu : u < N)
    (ε δ k : ℤ) (hε : ε = 1 ∨ ε = -1) (hδ1 : -1 ≤ δ) (hδ2 : δ ≤ 1) :
    (q : ℤ) + u' - N * ε - u - 1024 - δ ≠ 2049 * k := by
  intro h
  rcases hε with rfl | rfl <;> omega

#print axioms cross_tight
#print axioms cross_safe_256

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
