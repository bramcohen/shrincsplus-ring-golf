import Uniform2754HighSourceOrderedEventOrdSlicePast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11)

theorem past_ready {x w : Ticket} (h : targetPast k b x w)
    {i : Helper} (hi : readyFree k x b i) : readyFree k w b i := by
  refine ⟨⟨hi.1.rank,⟨hi.1.history.1,?_⟩,?_⟩,hi.2⟩
  · intro z hz y hy
    exact hi.1.history.2 z hz y ((past_log k b h i.rank z y).mp hy)
  intro y hy
  have he := hi.1.start y hy
  have hs : onS k w y (4*b.val) ↔ onS k x y (4*b.val) := by
    simp only [onS,h.1]
  rw [←he]
  by_cases hx : onS k x y (4*b.val)
  · rw [decide_eq_true hx,decide_eq_true (hs.mpr hx)]
  rw [decide_eq_false hx,decide_eq_false (mt hs.mp hx)]

theorem past_all (x : Ticket) (xs : List Helper)
    (h : ∀ i ∈ xs, readyFree k x b i) :
    ∀ w, targetPast k b x w → ∀ i ∈ xs, readyFree k w b i :=
  fun _ hw i hi => past_ready k b hw (h i hi)

#print axioms past_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
