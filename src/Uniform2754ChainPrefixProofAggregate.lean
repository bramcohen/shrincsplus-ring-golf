import Uniform2754ChainPrefixProofPooledCore
import Uniform2754ChainPhysicalInvoiceBatched
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace PooledRows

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

#print axioms fit
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
