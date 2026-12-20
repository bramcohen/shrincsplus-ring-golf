import Uniform2754HighSourceOrderedEventOrdGuardMean

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) {q : ℕ}

def target44 (x y : Ticket) := Event.path k y = Event.path k x ∧
    ∀ t < 44, Event.digits y t = Event.digits x t

def guardPay (z : Population q) :=
  Masks.ind (Guard (Event.terminal k ∘ z.2) (Event.terminal k z.1))

theorem target_rank (x y : Ticket) (r : Fin 255) : target44 k x (xr y r) ↔ target44 k x y := by
  have hp : Event.path k (xr y r) = Event.path k y := word_path_eq k (xr y r) y (xr_route y r)
  have hd : Event.digits (xr y r) = Event.digits y := by simp [Event.digits,xr]
  simp only [target44,hp,hd]

theorem guard_cell (z : Population q) :
    weight (exitCell k 11 z) (guardPay k) ≤
      weight (exitCell k 11 z) (fun _ => meanGuard k z.1 q (atCount k 44 z)) := by
  have he : exitCell k 11 z = fun w => target44 k z.1 w.1 ∧ history (group k z.1 z.2) w.2 := by
    funext w
    simp only [exitCell,target44,history,group,kept,and_assoc]
  rw [he,weight_pair,weight_pair]
  simp only [weight_const (history (group k z.1 z.2))]
  unfold weight
  rw [average_last]
  apply avgMono
  intro x
  simp only [target_rank]
  by_cases hx : target44 k z.1 x
  · simp only [hx,if_true]
    apply le_trans _ (guard_mean k z.1 z.2)
    apply avgMono
    intro r
    apply le_of_eq
    unfold probability
    apply congrArg avg
    funext y
    simp only [guardPay,last_end k z.1 hx.1]
    by_cases h : history (group k z.1 z.2) y <;> simp [h,Masks.ind]
  simp only [hx,if_false,avgConst,le_refl]

#print axioms guard_cell
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
