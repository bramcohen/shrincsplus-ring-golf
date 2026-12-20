import Uniform2754HighSourceOrderedEventOrdMaskCalcExpand
import Uniform2754HighSourceOrderedEventOrdProbeKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (p : Phase) (paid : Res) (fee : Fin 4 → ℚ) (S : Res)

/-- All terms with nonzero multiplier already select the forbidden
day. This allows the companion recurrence to select it explicitly. -/
def forcedMask (p : Phase) (S : Res) : Res := fun d => S d || decide (p = some d)

theorem forcedMask_eq (h : multiplier p paid fee S ≠ 0) :
    forcedMask p S = S := by
  funext d
  by_cases he : p = some d
  · have hs : S d = true := by
      by_contra hn
      apply h
      exact prod_eq_zero (mem_univ d) (by simp [bitCoeff,hn,he])
    simp [forcedMask,hs]
  simp [forcedMask,he]

theorem force_weight (F : Res → ℚ) :
    F S * multiplier p paid fee S =
      F (forcedMask p S) * multiplier p paid fee S := by
  by_cases h : multiplier p paid fee S = 0
  · simp [h]
  rw [forcedMask_eq p paid fee S h]

theorem forced_stay (k : Fin 3) (a : ℕ) (d : Fin 4) :
    stay k a p (forcedMask p S) d = stay k a p S d := by
  by_cases h : p = some d <;> simp [stay,forcedMask,h]

#print axioms force_weight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
