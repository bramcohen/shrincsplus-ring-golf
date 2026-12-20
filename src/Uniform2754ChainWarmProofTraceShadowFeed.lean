import Uniform2754ChainWarmProofTraceShadowBatch
import Uniform2754ChainWarmProofTraceShadowFee

namespace WarmCore.Intake.Shadow
open Token Finset LinearRow
set_option exponentiation.threshold 2048

theorem cast_acc (f : ℕ → ℕ) (n : ℕ) :
    (accumulate f n : ℚ) = ∑ i ∈ range n, (f i : ℚ) := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, Nat.cast_add, ih, sum_range_succ]

def feedWeight (g G t h : ℕ) :=
  if 1 < G+h then 0 else
    comb (G+h) h * 4^h * (comb (g+t-(G+h)) (t-h) * 2^(t-h))

theorem feed_eq (V : Samples) (l i g F G n t h : ℕ) :
    feed V l i g F G n t h =
      feedWeight g G t h * V (l-n) i (g+t) F (G+h) (n-t) := by
  simp only [feed, feedWeight, ite_mul, zero_mul]

variable {τ : Type} (pick : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → τ)

/-- The sample index is supplied by the caller so that this works both for
tuples of coordinates and for tables with their own indexing. -/
def cubeRow (l i g F G : ℕ) (D : Sheet) (j : ℕ) : LinearRow τ :=
  batch (fun n => batch (fun t => batch (fun h =>
    atom (pick (l-n) i (g+t) F (G+h) (n-t))
      ((feedWeight g G t h : ℚ) * (slotAmount l j (D n t) : ℚ) / ↑(2^500 : ℕ))
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    (min t 1+1)) (n+1)) (l+1)

theorem eval_cubeRow (l i g F G : ℕ) (D : Sheet) (j : ℕ) (V : Samples) (v : τ → ℚ)
    (hv : ∀ k i g F G m, v (pick k i g F G m) = (V k i g F G m : ℚ)) :
    (cubeRow pick l i g F G D j).eval v =
      (rawFee l (entries V l i g F G) D j : ℚ) / ↑(2^500 : ℕ) := by
  simp only [cubeRow, eval_batch, eval_atom, hv, rawFee, dot, entries, cast_acc,
    Nat.cast_mul, feed_eq, sum_mul, Finset.sum_div]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro h _
  ring

#print axioms eval_cubeRow
end WarmCore.Intake.Shadow
