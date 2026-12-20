import Uniform2754HighSourceOrderedEventOrdMarkerRoll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable {p : Price} {f : Value}

theorem tick_good (d : Fin 4) (r : Rate) (h : ∀ s, Good (p s)) (s : State) :
    Good (tick d r p s) := by
  constructor
  · intro x n
    cases s
    · exact r.active_nn ((h _).nn _ _) ((h _).nn _ _) ((h _).nn _ _)
    · exact mul_nonneg r.scale_nn (div_nonneg (add_nonneg ((h _).nn _ _) ((h _).nn _ _))
        (by norm_num))
    exact mul_nonneg r.scale_nn ((h _).nn _ _)
  intro x y hxy n
  have hp := pay_mono d hxy
  cases s
  · exact r.active_mono ((h _).mono hxy n) ((h _).mono hp n) ((h _).mono hxy n)
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add ((h _).mono hp n) ((h _).mono hp n)) (by norm_num)) r.scale_nn
  exact mul_le_mul_of_nonneg_left ((h _).mono hxy n) r.scale_nn

theorem roll_good (R : Schedule) (hf : Good f) (ds : List (Fin 4)) :
    ∀ s, Good (roll R f ds s) := by
  induction ds with
  | nil =>
    intro s
    cases s
    · exact hf
    · exact ⟨fun x n => hf.nn x (n+1),fun h n => hf.mono h (n+1)⟩
    exact hf
  | cons d ds ih => exact tick_good d (R d) ih

#print axioms roll_good
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
