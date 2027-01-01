import HeavyTargetMean2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target
open GuardPower.Exchange
variable (v : Data) (j t : ℕ)

def baseAt (x : Bits 7) :=
  mass v 0 + ∑ d : Fin 6, if zeros x (d.val+1) then mass v d.succ / 2 else 0

def forceAt (x : Bits 7) :=
  ∑ d : Fin 6, if j+d.val+1 = t then
    (if zeros x (d.val+1) then mass v d.succ / 2 else 0) else 0

def freeAt (x : Bits 7) :=
  ∑ d : Fin 6, ∑ i ∈ range (d.val+1), if j+i+1 = t then
    (if firstOne x i then mass v d.succ else 0) else 0

theorem base_avg : avg (baseAt v) = normal v := by
  unfold baseAt normal
  rw [avgPlus,avgConst,avgSeries]
  exact congrArg (mass v 0 + ·) (sum_congr rfl fun d _ => zero_mean d (mass v d.succ))

theorem force_avg : avg (forceAt v j t) = force v j t := by
  unfold forceAt force
  rw [avgSeries]
  refine sum_congr rfl fun d _ => ?_
  by_cases e : j+d.val+1 = t
  · simp only [e,if_true,zero_mean]
  simp only [e,if_false,avgConst]

theorem free_avg : avg (freeAt v j t) = free v j t := by
  unfold freeAt free
  rw [avgSeries]
  refine sum_congr rfl fun d _ => ?_
  rw [mean_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases e : j+i+1 = t
  · have lt := mem_range.mp hi
    simp only [e,if_true,first_mean i (by omega)]
  simp only [e,if_false,avgConst]

end Target

#print axioms Target.base_avg
#print axioms Target.force_avg
#print axioms Target.free_avg
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
