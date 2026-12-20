import Uniform2754HighSourceOrderedEventOrdSourceInteraction

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem roll_complementary (R : Schedule) {f : Value} (h : Complementary f)
    (ds : List (Fin 4)) : ∀ s, Complementary (roll R f ds s) := by
  induction ds with
  | nil =>
    intro s
    cases s
    · exact h
    · exact fun d e he x n => h d e he x (n+1)
    exact h
  | cons d ds ih =>
    intro s
    cases s
    · exact (((ih .active).scale (R d).stay_nn).add
        (((ih .active).pay d).scale (R d).resolve_nn)).add
        ((ih .companion).scale (R d).arrive_nn)
    · have hh := (((ih .companion).pay d).add ((ih .spent).pay d)).scale
        (by norm_num : (0 : ℚ) ≤ (2 : ℚ)⁻¹)
      have he : ∀ a : ℚ, a/2 = (2 : ℚ)⁻¹*a := by intro a; ring
      change Complementary (fun x n => (R d).scale *
        ((roll R f ds .companion (paid d x) n + roll R f ds .spent (paid d x) n) / 2))
      simp only [he]
      exact hh.scale (R d).scale_nn
    exact (ih .spent).scale (R d).scale_nn

#print axioms roll_complementary
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
