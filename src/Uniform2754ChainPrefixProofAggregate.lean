import Uniform2754ChainPrefixProofFinalCost
import Uniform2754ChainPhysicalInvoiceBatched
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

theorem fit (q : Fin 3 → Fin 28 → ℕ)
    (ok : (∑ k, ∑ i, q k i) ≤ 870209284)
    (rows : ∀ k (i : Fin 28), 3 ≤ i.val+1 → (∑ p, charge k i p) ≤ q k i) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  change Edge.late * 10^6 ≤ (batchedLateTicks:ℚ) / 2^20
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2^20),combined]
  have h : (∑ k, ∑ i, (q k i:ℚ)) ≤ 870209284 := by exact_mod_cast ok
  refine le_trans ?_ (h.trans batchedLegacy)
  refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
  by_cases hi : 3 ≤ i.val+1
  · exact rows k i hi
  have e (p : Fin 44) : charge k i p = 0 := by
    unfold charge;split
    · exact small _ (by assumption) _ _ (by omega)
    rfl
  simp [e]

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

#print axioms fit
#print axioms row
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
