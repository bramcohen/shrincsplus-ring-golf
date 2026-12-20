import Uniform2754HighSourceOrderedEventOrdSourceFar
import Uniform2754HighSourceOrderedEventOrdPositiveReset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem before_off (u : Fin 3) (r : Ticket) (j age x : ℕ) (ha : age ≤ 6)
    (hx : x ≤ 64) (s : Ticket) (h : occupied u r j (age,x) s)
    {t : ℕ} (ht : t ≤ j+1+age) (hl : j+1+age ≤ t+9) : ¬onS u r s t := by
  induction ht using Nat.decreasingInduction with
  | self => exact pin_off u r j age x (by omega) (by omega) s h
  | of_succ t ht ih =>
    intro ho
    have hn := ih (by omega)
    have hg : gap u r s (t+(j+1+age-t)) (j+1+age-t) :=
      DepartedGeo.departed_bound _ _ _ _ (Event.path u s).follows (Event.path u r).follows
        t ho hn _ (by omega)
    rw [Nat.add_sub_of_le (by omega : t ≤ j+1+age)] at hg
    exact pin_far u r j age x ha hx s h (by omega) hg

theorem before_miss (u : Fin 3) (r : Ticket) (j age x : ℕ) (ha : age ≤ 6)
    (hx : x ≤ 64) (s : Ticket) (h : occupied u r j (age,x) s)
    {t : ℕ} (ht : t < j+1+age) (hl : j+1+age ≤ t+8) : ¬resolves u r s t := by
  intro hr
  have ho := before_off u r j age x ha hx s h ht.le (by omega)
  have hg := gap_for u r s (resolve_gap u r s t ho hr) (j+1+age-(t+1))
  rw [Nat.add_sub_of_le ht] at hg
  exact pin_far u r j age x ha hx s h (by split <;> omega) hg

#print axioms before_miss
#print axioms before_off
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
