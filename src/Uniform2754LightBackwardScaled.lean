import Uniform2754LightBackwardFee
/-!
UNTESTED (not built by the author).

The scaled backward supersolution: a certified one-step ratio `a/b` (for the q16 tables `a = 999`, `b = 1000`) gives
the value bound with the geometric loss made explicit,

`a^r * value T w p r s ≤ b^r * V r s`,

where `V` is the certified supersolution (any family with `p ≤ V 0` and the scaled step
`a * ∑ s' ∈ T r s, w r s s' * V r s' ≤ b * V (r+1) s`).  `step_of_cap_tail` splits the step sum into the part priced
by the packed check (`cap`, arrivals up to the cutoff) and an explicit tail (arrivals beyond it), so the tail stays a
visible term.  No `sorry`.
-/
namespace Uniform2754.LightBackwardScaled
open Finset Uniform2754.LightBackward

theorem value_le_scaled {σ : Type} (T : ℕ → σ → Finset σ) (w : ℕ → σ → σ → ℕ) (p : σ → ℕ)
    (V : ℕ → σ → ℕ) (a b : ℕ) (h0 : ∀ s, p s ≤ V 0 s)
    (hstep : ∀ r s, a * ∑ s' ∈ T r s, w r s s' * V r s' ≤ b * V (r + 1) s) :
    ∀ r s, a ^ r * value T w p r s ≤ b ^ r * V r s := by
  intro r
  induction r with
  | zero => intro s; simpa [value] using h0 s
  | succ r ih =>
    intro s
    have e : value T w p (r + 1) s = ∑ s' ∈ T r s, w r s s' * value T w p r s' := rfl
    have h1 : a ^ (r + 1) * value T w p (r + 1) s =
        a * ∑ s' ∈ T r s, w r s s' * (a ^ r * value T w p r s') := by
      rw [e]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      ring
    have h2 : a * ∑ s' ∈ T r s, w r s s' * (b ^ r * V r s') =
        b ^ r * (a * ∑ s' ∈ T r s, w r s s' * V r s') := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      ring
    have h3 : ∑ s' ∈ T r s, w r s s' * (a ^ r * value T w p r s') ≤
        ∑ s' ∈ T r s, w r s s' * (b ^ r * V r s') :=
      Finset.sum_le_sum fun s' _ => Nat.mul_le_mul_left _ (ih s')
    calc a ^ (r + 1) * value T w p (r + 1) s
        = a * ∑ s' ∈ T r s, w r s s' * (a ^ r * value T w p r s') := h1
      _ ≤ a * ∑ s' ∈ T r s, w r s s' * (b ^ r * V r s') := Nat.mul_le_mul_left a h3
      _ = b ^ r * (a * ∑ s' ∈ T r s, w r s s' * V r s') := h2
      _ ≤ b ^ r * (b * V (r + 1) s) := Nat.mul_le_mul_left _ (hstep r s)
      _ = b ^ (r + 1) * V (r + 1) s := by ring

theorem step_of_cap_tail {σ : Type} (T : Finset σ) (w : σ → ℕ) (V : σ → ℕ) (a b cap tail Vn : ℕ)
    (hsum : ∑ s' ∈ T, w s' * V s' ≤ cap + tail) (h : a * cap + a * tail ≤ b * Vn) :
    a * ∑ s' ∈ T, w s' * V s' ≤ b * Vn :=
  calc a * ∑ s' ∈ T, w s' * V s' ≤ a * (cap + tail) := Nat.mul_le_mul_left a hsum
    _ = a * cap + a * tail := by ring
    _ ≤ b * Vn := h

#print axioms value_le_scaled
#print axioms step_of_cap_tail
end Uniform2754.LightBackwardScaled
