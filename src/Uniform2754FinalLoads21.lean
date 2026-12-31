import Uniform2754FinalOccurrence21
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
def retainedAt (i : Fin 26) : ℚ :=
 (∑ k : Fin 3, Load.commonPrice k i.succ.succ *
   ∑ d : Fin 4, occurrenceCost (deepAt (28+d.val)) k (i.val+3)) * 10^6
theorem retained_exact :
  tableCost actualFour = (∑ i : Fin 26, retainedAt i) / 10^6 := by
 unfold tableCost
 rw [sum_comm, Fin.sum_univ_succ]
 have small (i : Fin 28) (low : i.val+1 ≤ 2) :
   (∑ k, Load.commonPrice k i * actualFour k i) = 0 := by
  simp [actualFour,low]
 rw [small 0 (by decide),zero_add,Fin.sum_univ_succ,small (0 : Fin 27).succ (by decide),zero_add,Finset.sum_div]
 apply sum_congr rfl
 intro i _
 have more : ¬ i.succ.succ.val + 1 ≤ 2 := by simp
 unfold retainedAt
 rw [mul_div_cancel_right₀ _ (by norm_num)]
 simp only [actualFour,if_neg more]
 rfl
#print axioms retained_exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
