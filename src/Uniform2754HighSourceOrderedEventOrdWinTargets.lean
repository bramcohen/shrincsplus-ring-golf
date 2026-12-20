import Uniform2754HighSourceOrderedEventOrdWinFrequency

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α]

/-- Group targets by their entire frequency table. Keep one target
fixed across all helper powers and the convolution. -/
def targetMix (key : α → Days → ℚ) (F : (Days → ℚ) → ℚ) :=
  ∑ w ∈ univ.image key, ((univ.filter (fun i => key i = w)).card / (Fintype.card α : ℚ)) * F w

theorem avg_targets (key : α → Days → ℚ) (F : (Days → ℚ) → ℚ) :
    avg (fun i => F (key i)) = targetMix key F := by
  unfold avg targetMix
  rw [←sum_fiberwise_of_maps_to (fun i => mem_image_of_mem key (s:=univ) (a:=i)),sum_div]
  apply sum_congr rfl
  intro w _
  rw [div_mul_eq_mul_div]
  apply congrArg (· / (Fintype.card α : ℚ))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

#print axioms avg_targets
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
