import Uniform2752LargeFirstRequired

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Start

theorem avg_select {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
    {X : B → Type} [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] (S : B → Finset L)
    (F : Slice (Group S) X → ℚ) :
    avg (fun v => F (select (label S) v)) = avg F := by
  unfold avg
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ (Fintype.card (Pool (Option L) X) : ℚ)]
  exact uniform (label S) (distinct S) F

theorem avg_order {X : Type} [Fintype X] {F G : X → ℚ} (h : ∀ x, F x ≤ G x) :
    avg F ≤ avg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem fiber_order {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
    (e : X ≃ A × B) (t : X → A) {q : ℕ} (S : Finset (Fin q))
    {F G : X → (Fin q → X) → ℚ} (h : ∀ r a, F r a ≤ G r a) :
    avg (fun r => Start.fiber e (t r) S (F r)) ≤ avg (fun r => Start.fiber e (t r) S (G r)) := by
  exact avg_order fun r => sum_le_sum fun _ _ => avg_order fun _ => h r _

end Refresh

namespace Refresh
open Start Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def integrated (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (a : Bucket q) :=
  avg fun w => relaxed P k j b t a r (projected k a r w)

theorem integrate (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (a : Bucket q) :
    avg (fun v : Pool (Option (Fin q)) Ranks =>
      fee P k e j b t (helpers k a v) (rerank k r (v none))) ≤
        integrated P k j b t r a := by
  letI : ∀ z, Nonempty (Ranks z) := fun z => ⟨⟨0,(Paths.limits z.val).1⟩⟩
  refine le_trans ?_ (le_of_eq (avg_select (participants k a r)
    (fun w => relaxed P k j b t a r (projected k a r w))))
  exact avg_order (fee_upper P k e j b t a r)

theorem fiber_bound (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) :
    avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S (fun a => fee P k e j b t a r)) ≤
      avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S (integrated P k j b t r)) := by
  rw [fiber_ranks k S (fun r a => fee P k e j b t a r)]
  exact fiber_order (unpackTicket k) (Event.owner k) S
    (F := fun r a => avg fun v : Pool (Option (Fin q)) Ranks =>
      fee P k e j b t (helpers k a v) (rerank k r (v none)))
    (G := integrated P k j b t) (integrate P k e j b t)

end Refresh

#print axioms Refresh.avg_select
#print axioms Refresh.integrate
#print axioms Refresh.fiber_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
