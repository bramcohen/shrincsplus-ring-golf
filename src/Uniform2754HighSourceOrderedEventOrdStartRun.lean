import Uniform2754HighSourceOrderedEventOrdStartCap
import Uniform2754HighSourceOrderedEventOrdLinkRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (n : ℕ) (R : Fin 11 → Rule) (V : ℕ → ℕ → ℚ)

theorem from_zero (d : ℕ) (hd : d ≤ 11) (h : rowChecks k n R V 0 d) :
    avg (fun z : Population n => accumulated k R 0 d z * V d (clipped k (4*d) z)) ≤
      initialPrice k n (V 0) := by
  rw [←initial_cap]
  exact run_blocks k n R V 0 d (Nat.zero_le _) hd h

/-- A terminal payoff may be supplied separately. Its comparison
against the exit row is independent of the block transitions. -/
theorem from_zero_terminal (d : ℕ) (hd : d ≤ 11) (h : rowChecks k n R V 0 d)
    (G : Population n → ℚ) (hg : ∀ z, G z ≤ V d (clipped k (4*d) z)) :
    avg (fun z : Population n => accumulated k R 0 d z * G z) ≤ initialPrice k n (V 0) := by
  apply le_trans _ (from_zero k n R V d hd h)
  apply avgMono
  intro z
  exact mul_le_mul_of_nonneg_left (hg z) (accumulated_nn k n R V 0 d h z)

#print axioms from_zero
#print axioms from_zero_terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
