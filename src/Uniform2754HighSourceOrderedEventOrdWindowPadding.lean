import Uniform2754HighSourceOrderedEventOrdWindowData
import Uniform2754HighSourceOrderedEventOrdWindowMonotone

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace WindowRow
variable (B : WindowRow) (k : Fin 3) (b : Fin 11) (q m : ℕ)

/-- The front uses the exact free population. Padding is confined to
ordinary blocks, where an additional helper cannot hurt. -/
theorem padding {u v : ℕ → ℚ} (h : B.Checked k b q m u v) :
    B.Padding k b q m v := by
  intro c _ n _ _ ha hf a
  unfold padded
  by_cases he : B.phase = none
  · rw [if_pos he]
    by_cases ho : 16 ≤ c
    · simp only [Plan.price,ho,if_true,le_refl]
    simp only [Plan.price,ho,if_false,plan,he,Plan.factor,one_mul,Nat.add_sub_cancel_left]
    exact away_increasing k b a.1 B.fee v a.2.val h.fees h.nn h.mono c _ _ ha
  rw [if_neg he,hf he]

#print axioms padding
end WindowRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
