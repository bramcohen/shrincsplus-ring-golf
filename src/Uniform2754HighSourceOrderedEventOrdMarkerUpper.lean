import Uniform2754HighSourceOrderedEventOrdMarkerGood

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable {p t : Price} {r u : Rate} {R U : Schedule} {f g : Value}

theorem tick_upper (d : Fin 4) (h : r.Encloses u) (ht : ∀ s, Good (t s)) (le : p ≤ t) :
    tick d r p ≤ tick d u t := by
  intro s x n
  cases s
  · exact (r.active_mono (le .active x n) (le .active (paid d x) n)
      (le .companion x n)).trans (h.active_le ((ht _).nn _ _)
        ((ht _).mono (pay_le d x) n) ((ht _).nn _ _))
  · have hp := add_le_add (le .companion (paid d x) n) (le .spent (paid d x) n)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp
      (show (0:ℚ) ≤ 2 by norm_num)) r.scale_nn).trans
      (mul_le_mul_of_nonneg_right h.scale_le
        (div_nonneg (add_nonneg ((ht _).nn _ _) ((ht _).nn _ _)) (by norm_num)))
  exact (mul_le_mul_of_nonneg_left (le .spent x n) r.scale_nn).trans
    (mul_le_mul_of_nonneg_right h.scale_le ((ht _).nn _ _))

theorem roll_upper (ds : List (Fin 4)) (h : ∀ d, (R d).Encloses (U d))
    (hg : Good g) (le : f ≤ g) : roll R f ds ≤ roll U g ds := by
  induction ds with
  | nil =>
    intro s x n
    cases s
    · exact le x n
    · exact le x (n+1)
    exact le x n
  | cons d ds ih => exact tick_upper d (h d) (roll_good U hg ds) ih

#print axioms roll_upper
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
