import Uniform2754ChainWarmProofTraceShadowIncoming
import Uniform2754ChainWarmProofTraceShadowFeed

namespace WarmCore.Intake.Shadow
open Finset
set_option exponentiation.threshold 2048

variable {σ τ : Type} {size : σ → ℕ} {x : σ}
  (cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
  (hc : ∀ k i g c F G C, size (cell k i g c F G C) = k+i+g+c)
  (N l i g F G : ℕ) (hx : size x = l+i+g) {ρ : ℚ} (hρ : 1 ≤ ρ)

/-- A complete output row. Neither the cube rate nor any of the ranges
depends on the load. n and t count arrivals, h selects the flag arm. -/
def transition (rate : ℕ → ℕ → ℚ) (hr : ∀ n t, 0 ≤ rate n t) : Row σ size x :=
  Row.collect (fun n => Row.collect (fun t => Row.collect (fun h =>
    if hv : t ≤ n ∧ n ≤ l then
      incomingAge (l-n+i+(g+t)) (n-t) (x := x) (size := size) (by omega)
        (fun c C => cell (l-n) i (g+t) c F (G+h) C)
        (fun c C => hc _ _ _ _ _ _ _) hρ
        (mul_nonneg (Nat.cast_nonneg (feedWeight g G t h)) (hr n t)) N
    else Row.empty size x) (min t 1+1)) (n+1)) (l+1)

def slotRate (l j : ℕ) (D : Sheet) (n t : ℕ) : ℚ :=
  (slotAmount l j (D n t) : ℚ) / ↑(2^500 : ℕ)

theorem slotRate_nonneg (l j : ℕ) (D : Sheet) (n t : ℕ) : 0 ≤ slotRate l j D n t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Factor the formal row at the exact sample boundary, before adding
the sample and fee ceiling allowances. -/
theorem transition_factor (q : ℕ) (D : Sheet) (j : ℕ)
    (slot : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → τ) (age : τ → LinearRow σ)
    (ha : ∀ k i g F G m, age (slot k i g F G m) =
      paddedAge N q (k+i+g) m hρ (fun c C => cell k i g c F G C)) (W : σ → ℚ) :
    (transition cell hc N l i g F G hx hρ (slotRate l j D) (slotRate_nonneg l j D)).applyQ q W =
      (cubeRow slot l i g F G D j).eval (fun s => (age s).eval W) := by
  simp only [transition, Row.apply_collect, cubeRow, LinearRow.eval_batch,
    LinearRow.eval_atom, ha]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro h _
  rw [dif_pos (show t ≤ n ∧ n ≤ l from
    ⟨Nat.le_of_lt_succ (mem_range.mp ht), Nat.le_of_lt_succ (mem_range.mp hn)⟩),
    apply_incomingAge, slotRate, mul_div_assoc]

#print axioms transition_factor
end WarmCore.Intake.Shadow
