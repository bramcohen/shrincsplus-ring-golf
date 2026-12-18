import Split
namespace Short2755.Primary.Deep
open Windows Credit Coverage EndPairs Finset
set_option maxHeartbeats 4000000

-- Conditional on the first coowner and phase, m of n possible second
-- strings reach the same terminal owner. A half-uniform mixture is
-- unbiased after these two corrections, even when m = n.
def prob (hit : Prop) [Decidable hit] (n m : ℚ) :=
  1/(2*n) + if hit then 1/(2*m) else 0
def correction (hit : Prop) [Decidable hit] (n m : ℚ) :=
  if hit then 2*m/(m+n) else 2

theorem corrected {α : Type} [Fintype α] (hit : α → Prop) [DecidablePred hit]
    (f : α → ℚ) {n m : ℚ} (hn : 0 < n) (hm : 0 < m) :
    (∑ x, prob (hit x) n m * (correction (hit x) n m * f x)) =
    (∑ x, f x)/n := by
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  by_cases h : hit x
  · simp only [prob,correction,if_pos h]
    field_simp
  · simp only [prob,correction,if_neg h]
    field_simp
    ring

-- Proposed sub-budgets only, with no stochastic premise discharged.
theorem plan (w : Row) (hw : w ∈ tightTable) (p12 earlier rest : ℚ)
    (last : p12 ≤ (5/10000)*(part true w).m)
    (other : earlier ≤ (5/10000)*(part true w).m)
    (remaining : rest ≤ (2/1000)*(part true w).m) :
    p12 + earlier + rest ≤ EndPairs.room w := by
  linarith only [reserveAll w hw,last,other,remaining]
#print axioms corrected
#print axioms plan
end Short2755.Primary.Deep
