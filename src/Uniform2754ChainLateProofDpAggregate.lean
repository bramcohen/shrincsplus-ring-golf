import Uniform2754LateRowParts
import Uniform2754ChainLateProofSplit
import Uniform2754ChainPhysicalInvoiceMixed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def combined (B : Budget) (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  B.direct j k i + B.proj j k i + B.inc j k i

def aggregate (B : Budget) : ℕ :=
  ∑ j : Fin 44, if 32 ≤ j.val then
    ∑ k : Fin 3, ∑ i : Fin 28, if 3 ≤ i.val+1 then combined B j k i else 0
  else 0

/-- The mixed invoice constrains the sum. Each row can spend its own three budgets. -/
theorem aggregateFit (B : Budget) (directFits : DirectFits B) (projFits : ProjFits B)
    (incFits : IncFits B) (room : aggregate B ≤ 870209284) :
    Edge.late * 10^6 ≤ mixedTargets.late := by
  change Edge.late * 10^6 ≤ (870209284 : ℚ) / 2^20
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2^20)]
  refine le_trans ?_ (show (aggregate B : ℚ) ≤ 870209284 by exact_mod_cast room)
  unfold aggregate Edge.late
  push_cast
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro j _
  by_cases h : 32 ≤ j.val
  · simp only [h, if_true, smallBill, tableCost, sum_mul]
    refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
    change cell j k i ≤ _
    by_cases hi : 3 ≤ i.val+1
    · have hi2 : 2 ≤ i.val := by omega
      simp only [hi2, if_true, splitCell]
      exact rowOfParts B (combined B) (fun _ _ _ _ => le_rfl)
        directFits projFits incFits j k i ⟨h,hi⟩
    have hi2 : ¬ 2 ≤ i.val := by omega
    simp [hi2,small j h k i (by omega)]
  simp [h]

#print axioms aggregateFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
