import Uniform2754HighSourceOrderedEventOrdGuardFixed
import Uniform2754HighSourceOrderedEventOrdGuardLast
import Uniform2754HighSourceOrderedEventOrdGuardRedirect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) (x : Ticket) {q : ℕ}

def meanGuard (q c : ℕ) := avg (fun r => fixed k (xr x r) q c)

theorem fixed_last (z : Helpers q) (r : Fin 255) :
    probability (fun b => history (group k x z) b ∧
      Guard (Event.terminal k ∘ b) (Event.terminal k (xr x r))) ≤
      probability (history (group k x z)) * fixed k (xr x r) q (atCount k 44 (x,z)) := by
  have he : group k (xr x r) z = group k x z := by
    funext i
    exact redirect_log k x _ (rank_past x r)
  have hp : Event.path k (xr x r) = Event.path k x := word_path_eq k (xr x r) x (xr_route x r)
  have hc : atCount k 44 (xr x r,z) = atCount k 44 (x,z) := by
    rw [←centers_card,←centers_card]
    apply congrArg Finset.card
    ext i
    simp only [centers,mem_filter]
    simp only [onS,hp]
  have h := end_fixed k (xr x r) z
  rw [he,hc] at h
  exact h

theorem guard_mean (z : Helpers q) :
    avg (fun r => probability (fun b => history (group k x z) b ∧
      Guard (Event.terminal k ∘ b) (Event.terminal k (xr x r)))) ≤
      probability (history (group k x z)) * meanGuard k x q (atCount k 44 (x,z)) := by
  apply (avgMono (fixed_last k x z)).trans
  unfold meanGuard avg
  rw [←mul_sum,mul_div_assoc]

theorem last_end {y : Ticket} (hp : Event.path k y = Event.path k x) (r : Fin 255) :
    Event.terminal k (xr y r) = Event.terminal k (xr x r) := by
  have hy : Event.path k (xr y r) = Event.path k y := word_path_eq k (xr y r) y (xr_route y r)
  have hx : Event.path k (xr x r) = Event.path k x := word_path_eq k (xr x r) x (xr_route x r)
  simp only [Event.terminal,hy,hx,hp,Event.last,xr_last]

#print axioms guard_mean
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
