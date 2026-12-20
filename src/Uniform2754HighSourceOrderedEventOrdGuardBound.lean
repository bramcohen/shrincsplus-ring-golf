import Uniform2754HighSourceOrderedEventOrdGuardCanonical
import Uniform2754HighSourceOrderedEventOrdGuardExit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def guardRow (q c : ℕ) := if c < 16 then lastPrice q c else (1 : ℚ)

theorem guard_exit (k : Fin 3) (q : ℕ) (V : ℕ → ℕ → ℚ)
    (h : ∀ i ≤ 16, guardRow q i ≤ V 11 i) :
    exitChecks k q V 11 (guardPay k) := by
  intro z
  have hc := h (clipped k 44 z) (min_le_left _ _)
  apply le_trans _ (weight_le_on (exitCell k 11 z) (fun _ => guardRow q (clipped k 44 z))
    (fun _ => V 11 (clipped k 44 z)) (fun _ _ => hc))
  unfold clipped guardRow
  by_cases hs : atCount k 44 z < 16
  · rw [min_eq_right hs.le,if_pos hs]
    have hu := guard_cell k z
    rw [mean_eq] at hu
    exact hu
  rw [min_eq_left (le_of_not_gt hs),if_neg (lt_irrefl _)]
  apply weight_le_on
  intro w _
  unfold guardPay Masks.ind
  split <;> norm_num

#print axioms guard_exit
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
