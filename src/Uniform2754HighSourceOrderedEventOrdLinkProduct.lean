import Uniform2754HighSourceOrderedEventOrdMultiAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem weight_pair {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (H : X → Prop) (K : Y → Prop) (F : X × Y → ℚ) :
    weight (fun w => H w.1 ∧ K w.2) F =
      weight H (fun x => weight K (fun y => F (x,y))) := by
  unfold weight
  rw [avgProd]
  apply congrArg avg
  funext x
  by_cases hx : H x
  · simp only [hx,true_and,ite_true]
  simp only [hx,false_and,ite_false,avgConst]

theorem weight_le_on {X : Type} [Fintype X] (K : X → Prop) (F G : X → ℚ)
    (h : ∀ x, K x → F x ≤ G x) : weight K F ≤ weight K G := by
  unfold weight
  apply avgMono
  intro x
  by_cases hx : K x
  · simp only [hx,ite_true]
    exact h x hx
  simp [hx]

#print axioms weight_pair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
