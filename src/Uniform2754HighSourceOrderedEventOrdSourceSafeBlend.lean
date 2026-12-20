import Uniform2754HighSourceOrderedEventOrdSourceTargetBlend
import Uniform2754HighSourceOrderedEventOrdSourceInteraction
import Uniform2754HighSourceOrderedEventOrdMarkerPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem Complementary.safe_mask {f : Value} (h : Complementary f) (p : Phase) :
    Complementary (fun x n => f (safe p x) n) := by
  have keep (d : Fin 4) (x : Res) :
      safe p (paid d x) = if p = some d then safe p x else paid d (safe p x) := by
    funext i
    by_cases hi : i = d
    · subst i
      by_cases hp : p = some d <;> simp [safe,paid,hp]
    by_cases hp : p = some d <;> simp [safe,paid,hp,hi]
  intro d e he x n
  by_cases hd : p = some d
  · simp only [keep,if_pos hd,sub_self,le_refl]
  by_cases hg : p = some e
  · simp only [keep,if_pos hg,if_neg hd,le_refl]
  simpa only [keep,if_neg hd,if_neg hg] using h d e he (safe p x) n

#print axioms Complementary.safe_mask
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
