import Uniform2754ChainPrefixProofFinalCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace PooledRows

def charge (k : Fin 3) (i : Fin 28) (p : Fin 44) :=
  if 32 ≤ p.val then cell p k i else 0

theorem combined :
    Edge.late * 10^6 * 2^20 = ∑ k, ∑ i, ∑ p, charge k i p := by
  unfold Edge.late
  rw [sum_mul,sum_mul]
  conv_rhs =>
    arg 2;ext k;rw [sum_comm]
  rw [sum_comm (f:=fun (k : Fin 3) (p : Fin 44) => ∑ i, charge k i p)]
  apply sum_congr rfl
  intro p _
  by_cases hp : 32 ≤ p.val
  · simp only [hp,if_true,smallBill,tableCost,sum_mul,charge,cell]
  simp [hp,charge]

theorem row {k : Fin 3} {i : Fin 28} (L : Fin 44 → ℚ) (q : ℕ)
    (d : ∀ p : Fin 44, 32 ≤ p.val → direct p k i ≤ L p)
    (h : (∑ p : Fin 44, if 32 ≤ p.val then
      L p + projected p k i + incomplete p k i else 0) ≤ q) :
    (∑ p, charge k i p) ≤ q := by
  refine le_trans (sum_le_sum ?_) h
  intro p _
  unfold charge
  split
  · rw [splitCell]
    exact add_le_add (add_le_add (d p (by assumption)) le_rfl) le_rfl
  exact le_rfl

#print axioms row
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
