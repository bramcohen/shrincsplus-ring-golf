import Uniform2754ChainPhysicalInvoiceSplit

/-! UNTESTED. The served triple invoice starts at load four.
The extra row in the physical ledger vanishes at load three. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem served_tripleRows (j : Fin 44) : served tripleRows j = physicalThree j := by
  funext k i
  by_cases hi : 4 ≤ i.val+1
  · simp only [served, tripleRows, physicalThree, hi, and_true,
      if_neg (show ¬ i.val+1 ≤ 2 by omega)]
  rw [served, if_neg (fun h => hi h.2)]
  by_cases small : i.val+1 ≤ 2
  · rw [physicalThree, if_pos small]
  have eq : i = (2 : Fin 28) := Fin.ext (show i.val = 2 by omega)
  subst i
  exact (Major.tripleZero j k).1.symm

theorem tripleRows_actual : totalCost tripleRows = actualThree * 10^6 := by
  rw [totalCost, ← arrange, actualThree]
  simp_rw [served_tripleRows]

theorem tripleRows_rebate : totalCost tripleRows = totalOrdered * 10^6 - rebate := by
  rw [tripleRows_actual, rebate, sub_mul, sub_sub_cancel]

#print axioms tripleRows_actual
#print axioms tripleRows_rebate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
