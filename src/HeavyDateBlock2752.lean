import HeavyDateEntries2752
import HeavyWordBill2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace Compact

theorem block_eq (p : Rates) (k : Fin 3) (j : ℕ) (z : Fin 11) (e : ℕ) :
    limited ((schedule k j p).stages z) e = block p k j z e := by
  by_cases hz : z.val = (j+1)/4
  · simp only [block,hz,if_true,limited,schedule,action,withNormal,preBlock,
      sum_add_distrib,← mul_sum,contract]
  · simp only [block,hz,if_false,limited,schedule,action,preBlock,contract]

theorem early_zero (v : WordTariff.Data) (k : Fin 3) (j : ℕ) (z : Fin 11) (e : ℕ)
    (early : z.val < (j+1)/4) :
    (block (WordTariff.rates v k j) k j z e).change = 0 := by
  funext i t
  simp only [block,if_neg early.ne,preBlock,entrySum,WordTariff.rates,
    fun l => WordTariff.before v j z l early,ite_self,sum_const_zero,Pi.zero_apply]

def blocks (p : Rates) (k : Fin 3) (j e : ℕ) :=
  List.ofFn fun z => block p k j z e

theorem fold_eq (p : Rates) (k : Fin 3) (q j e : ℕ) (r : ℚ → ℚ) :
    directedValue (schedule k j p).stages (start k q) (terminal (schedule k j p)) r e =
      dot (initial k q) (evaluate r (blocks p k j e) (terminal (schedule k j p))).2 := by
  simp [directedValue,pair,start,block_eq,blocks,dot]

end Compact

#print axioms Compact.block_eq
#print axioms Compact.early_zero
#print axioms Compact.fold_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
