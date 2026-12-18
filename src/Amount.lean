import ByOwner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Rare
open ShrincsGolfCandidate.CodeW Finset Measure Windows Credit Coverage
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 5000

def fast (q k : ℕ) :=
  if k ≤ q then q.factorial / (k.factorial * (q-k).factorial) else 0
theorem fastEq (q k : ℕ) : q.choose k = fast q k := by
  unfold fast
  split
  next h => exact Nat.choose_eq_factorial_div_factorial h
  next h => exact Nat.choose_eq_zero_of_lt (by omega)

def cost (i : Fin 31) (k : ℕ) :=
  scale * ((slot (layer i) : ℚ)/Zm) * ((load i).choose k * (9/4096 : ℚ)^k)

theorem sixteen : ∀ i : Fin 31, cost i 16 ≤ (1/20000) * Cells.baseline i := by
  unfold cost
  simp_rw [fastEq]
  decide +kernel

theorem seventeen : ∀ i : Fin 31, cost i 17 ≤ (1/10000000) * Cells.baseline i := by
  unfold cost
  simp_rw [fastEq]
  decide +kernel

theorem budget (w : Row) (hw : w ∈ tightTable) {k : ℕ} {x : ℚ} (hx : 0 ≤ x)
    (h : ∀ i, cost i k ≤ x * Cells.baseline i) :
    ∑ i, Cells.weight w i * cost i k ≤ x * (part true w).m := by
  rw [←Cells.total w hw,mul_sum]
  apply sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (h i) (Cells.nonneg w i)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Cells.table w hw i).1 hx
#print axioms sixteen
#print axioms seventeen
#print axioms budget
end Short2755.Primary.Grid.Join.CoverageSplit.Rare
