import Uniform2754HighSourceOrderedEventOrdLinkStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable {X I : Type} [Fintype X] [DecidableEq I]

/-- An average comparison on each history can be multiplied by any
nonnegative function of the history. Empty cells need no division. -/
theorem weighted_history (key : X → I) (A F G : X → ℚ)
    (ha : ∀ z w, key w = key z → A w = A z) (hn : ∀ z, 0 ≤ A z)
    (h : ∀ z, weight (fun w => key w = key z) F ≤ weight (fun w => key w = key z) G) :
    avg (fun z => A z * F z) ≤ avg (fun z => A z * G z) := by
  rw [←weight_all,←weight_all (fun z => A z * G z)]
  apply weighted_parts _ key
  intro z _
  have he : ∀ B : X → ℚ,
      weight (fun w => True ∧ key w = key z) (fun w => A w * B w) =
        A z * weight (fun w => key w = key z) B := by
    intro B
    rw [←weight_mul]
    unfold weight
    apply congrArg avg
    funext w
    by_cases hw : key w = key z
    · simp [hw,ha z w hw]
    simp [hw]
  rw [he,he]
  exact mul_le_mul_of_nonneg_left (h z) (hn z)

#print axioms weighted_history
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
