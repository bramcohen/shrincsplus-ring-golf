import Uniform2754IncompleteD1ProfileRows
import Uniform2754IncompletePrefixQuoteBudget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix Layout

theorem rawTrace {q : ℕ} (j : Fin 44) (k : Fin 3) (hn : 0 < q) (d : ℕ) :
    avg (fun x => rawMoment k j hn x d) ≤ traceAmount k j q d := by
  unfold traceAmount
  rw [←selectedAverage]
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  rw [rawAverage,avg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro y _
  apply traceBridge univ
    (fun tr : Trace q j.val => LateCount.Full.Alive.Prefix.observed k x y tr (j.val+1))
    (selectedPay k (dateTariff k j d) x y)
  · exact fun tr _ => payNN (dateTariffNN _ _ _) x y tr
  intro p r e
  obtain ⟨tr,eq,pay⟩ := payCover (F:=dateTariff k j d) (fun _ _ _ => rfl) e
  exact ⟨tr,mem_univ _,eq,pay⟩

theorem momentTrace (j : Fin 44) (k : Fin 3) (i : Fin 28) (d : ℕ) :
    (moments j k i d : ℚ) ≤ traceAmount k j (i.val+1) d * rateScale k j ^ d := by
  rw [historyMoment,←historySum]
  exact mul_le_mul_of_nonneg_right (rawTrace j k _ d) (pow_nonneg (scalePositive k j).le d)

#print axioms momentTrace
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
