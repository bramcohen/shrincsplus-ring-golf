import Uniform2754HighSourceOrderedEventOrdBellmanTable
import Uniform2754HighSourceOrderedEventOrdBellmanValue
import Uniform2754HighSourceOrderedEventOrdPositiveRetained

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (V : Table) (H : Ticket → Prop)
  (z : Ticket) (d : Fin 4)

theorem separate {y : Ticket} {t : ℕ} (ho : ¬onS k x y t) (hp : resolves k x y t) :
    ¬onS k x y (t+1) := by
  have hg := resolve_gap k x y t ho hp
  exact gap_off k x y hg (by split <;> decide)

theorem away_value {y : Ticket} (h : sameLog k x H z (a+d.val) y)
    (ho : ¬onS k x z (a+d.val)) :
    let W := nextValue V d (board k x a d.val z)
    score k x a V (d.val+1) y = W false false +
      (if resolves k x y (a+d.val) then W true false - W false false else 0) +
      (if onS k x y (a+d.val+1) then W false true - W false false else 0) := by
  rw [score_next,board_eq k x a h]
  by_cases hp : resolves k x y (a+d.val)
  · have hs := separate k x (log_off k x H z ho y h) hp
    simp [hp,hs]
  by_cases ha : onS k x y (a+d.val+1) <;> simp [hp,ha]

theorem away_step {pat : Pat} (hv : Rows k a V pat) (hr : ranksOnly H)
    (ht : a+d.val < 46) (ho : ¬onS k x z (a+d.val)) :
    let K := sameLog k x H z (a+d.val)
    weight K (score k x a V (d.val+1)) ≤ weight K (score k x a V d.val) := by
  let m := board k x a d.val z
  let K := sameLog k x H z (a+d.val)
  have e : ∀ y, K y → score k x a V d.val y = V d.val m false := by
    intro y h
    rw [score_eq k x a V h]
    simp [score,m,ho]
  have hc := actual_rates k x H z hr ht ho
  let W := nextValue V d m
  have hp := price_parts K (score k x a V (d.val+1))
    (fun y => resolves k x y (a+d.val)) (fun y => onS k x y (a+d.val+1))
    (W false false) (W true false) (W false true) (dailyRate k (a+d.val))
    hc.1 hc.2 (hv.hit d m) (hv.entry d m) (fun _ h => away_value k x a V H z d h ho)
  exact hp.trans ((mul_le_mul_of_nonneg_left (hv.away d m) (probNN K)).trans
    (fixed_value K _ _ e).symm.le)

#print axioms away_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
