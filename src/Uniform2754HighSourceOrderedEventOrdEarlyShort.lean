import Uniform2754HighSourceOrderedEventOrdEarlyCut8
import Uniform2754HighSourceOrderedEventOrdEarlyChoices

/-! The window coefficient is bounded by a list of occurrence choices
of depth at most six. The list position distinguishes equal weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Choice
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {R : ℕ → Slice} {E : Field} {A : Finset Pin}

def shortChoices (R : ℕ → Slice) (E : Field) (A : Finset Pin) (S : Slice) :=
  join (combine (S.toList.map fun y => idle :: choices R E A 6 7 y y))
    (combine ((range 5).toList.map fun j =>
      combine ((R (8+j)).toList.map (launchChoices R E A 14 (8+j)))))

theorem start_short (h : ∀ p ∈ A, p.1 ≤ 13) (y : Site) :
    start R E A 46 7 y = 1 + live R E A 6 7 y y := by
  unfold start
  rw [live_cut _ _ _ _ _ h]
  rfl

theorem launch_short (h : ∀ p ∈ A, p.1 ≤ 13) (j : ℕ)
    (hj : j ∈ range 5) (x : Site) :
    launch R E A 46 (8+j) x = launch R E A 14 (8+j) x := by
  have hj' := mem_range.mp hj
  refine prod_congr rfl fun c _ => ?_
  rw [live_cut (46-(8+j+1)) _ _ _ _ h]
  rw [show min (46-(8+j+1)) (13-(8+j)) = 14-(8+j+1) by omega]

theorem short_render (h : ∀ p ∈ A, p.1 ≤ 13) (S : Slice) :
    (∏ y ∈ S, start R E A 46 7 y) *
      (∏ j ∈ range 38, ∏ x ∈ R (8+j), launch R E A 46 (8+j) x) =
        render (shortChoices R E A S) := by
  rw [shortChoices,render_join,render_product,render_product]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun y _ => ?_
    rw [render_cons, atom_idle, render_choices, start_short h]
  · have hs : range 5 ⊆ range 38 := range_mono (by decide)
    rw [← prod_subset hs (f := fun j => ∏ x ∈ R (8+j), launch R E A 46 (8+j) x) ?_]
    · refine prod_congr rfl fun j hj => ?_
      rw [render_product]
      refine prod_congr rfl fun x _ => ?_
      rw [render_launch, launch_short h j hj]
      rfl
    · intro j _ hn
      have hj : 5 ≤ j := Nat.le_of_not_lt (fun hlt => hn (mem_range.mpr hlt))
      apply prod_eq_one
      intro x _
      unfold launch
      refine prod_eq_one fun c _ => ?_
      rw [live_late _ _ _ _ (fun p hp => (h p hp).trans (by omega)), add_zero]

variable {path : ℕ → Site} {bit : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bit t)) (h0 : path 0 = 0)
local notation "Q" => fullRoots path bit

include hp h0 in
theorem short_score (he : ∀ t x, 0 ≤ E t x) (hup : ∀ t x, E t x ≤ 1)
    (ha : ∀ p ∈ A, 8 < p.1) (hz : ∀ p ∈ A, p.1 ≤ 13) :
    relaxed Q E 46 A ≤
      ((shortChoices Q E A (starts8 path bit)).map (Choice.score A)).sum := by
  rw [← render_coeff, ← short_render hz]
  exact cut8 hp h0 he hup ha

#print axioms short_score
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
