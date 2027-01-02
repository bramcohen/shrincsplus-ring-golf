import Uniform2752LargeDirect
import Uniform2752MarkedPartition

/-!
# H1 from estimates on retained physical draws

The first three rows restrict actual ticket draws. Sweep and First include
their respective explicit spill charges in the row budget. Middle needs
only the retained sum, since the separate 21242 budget in LargeDirect
already pays the marked spill over all live pairs. The last eight dates
carry no restriction. All four hypotheses are probability estimates.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section

theorem heavy_of_retained
    (sweepRetained : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
      W k (i+1) * (sweepCharge k (i+1) + prob (i+1) (fun a r =>
        Event.regular k a r ∧ sweepAllowed (MiddleBand.physical k (i+1)) a r)) ≤ sweepTicks k (i+1))
    (firstRetained : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * ((∑ j ∈ range 26, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r)) +
          spillS (Event.width k) (i+1)) ≤ firstPrice k (i+1))
    (middleRetained : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r)) ≤ midPrice k (i+1))
    (finalDate : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j) :
    10^6 * largeBill coreHeavy ≤ 71358/100 := by
  refine heavy_of_pointwise ⟨?_,?_,?_,finalDate⟩
  · intro k i hi hl hq
    exact sweep_unrestricted k (i+1) (fun a r => Event.regular k a r)
      (W_nonneg k (i+1)) (sweepRetained k i hi hl hq)
  · intro k i hi hl hq
    exact early_unrestricted k (i+1) (W_nonneg k (i+1)) (firstRetained k i hi hl hq)
  · intro k i hi hl hq
    exact unrestricted (physical_counts k (i+1)) (W_nonneg k (i+1))
      (middleRetained k i hi hl hq)

#print axioms heavy_of_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
