import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!
UNTESTED (not built by the author).

Backward fee supersolutions.  The backward form of `LightSupersolution`: instead of a table bounding the forward masses
of a layer recursion, a table `U` bounds the expected downstream fee of every state.

With `r` steps remaining, `value r s` is the fee of `s`: `value 0 = p` (the terminal payoff) and
`value (r+1) s = ∑ s' ∈ T r s, w r s s' * value r s'`, where `T r s` are the successors of `s` and `w r s s'` the
weights.  A table `U r` with `p ≤ U 0` and the one-step condition `∑ s' ∈ T r s, w r s s' * U r s' ≤ U (r+1) s`
bounds every fee: `value r s ≤ U r s` (`value_le`), and so every total weighted by masses `m` of the starting states
(`weighted_value_le`).  A product-form `U` only has to satisfy the one-step condition, summed over the successors of a
state with the exact multiplier of each transition.  No `sorry`.
-/
namespace Uniform2754.LightBackward
open Finset

/-- The fee of a state with `r` steps remaining. -/
def value {σ : Type} (T : ℕ → σ → Finset σ) (w : ℕ → σ → σ → ℕ) (p : σ → ℕ) : ℕ → σ → ℕ
  | 0 => p
  | r + 1 => fun s => ∑ s' ∈ T r s, w r s s' * value T w p r s'

theorem value_le {σ : Type} (T : ℕ → σ → Finset σ) (w : ℕ → σ → σ → ℕ) (p : σ → ℕ) (U : ℕ → σ → ℕ)
    (h0 : ∀ s, p s ≤ U 0 s)
    (hstep : ∀ r s, ∑ s' ∈ T r s, w r s s' * U r s' ≤ U (r + 1) s) :
    ∀ r s, value T w p r s ≤ U r s := by
  intro r
  induction r with
  | zero => exact h0
  | succ r ih =>
    intro s
    exact (sum_le_sum fun s' _ => Nat.mul_le_mul_left _ (ih s')).trans (hstep r s)

theorem weighted_value_le {σ : Type} (T : ℕ → σ → Finset σ) (w : ℕ → σ → σ → ℕ) (p : σ → ℕ)
    (U : ℕ → σ → ℕ) (h0 : ∀ s, p s ≤ U 0 s)
    (hstep : ∀ r s, ∑ s' ∈ T r s, w r s s' * U r s' ≤ U (r + 1) s)
    (S : Finset σ) (m : σ → ℕ) (r : ℕ) :
    ∑ s ∈ S, m s * value T w p r s ≤ ∑ s ∈ S, m s * U r s :=
  sum_le_sum fun s _ => Nat.mul_le_mul_left _ (value_le T w p U h0 hstep r s)

#print axioms value_le
#print axioms weighted_value_le
end Uniform2754.LightBackward
