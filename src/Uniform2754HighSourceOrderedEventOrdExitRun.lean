import Uniform2754HighSourceOrderedEventOrdExitWeight
import Uniform2754HighSourceOrderedEventOrdExitKnown
import Uniform2754HighSourceOrderedEventOrdStartRun
import Uniform2754HighSourceOrderedEventOrdStartTail

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable (k : Fin 3) (n : ℕ) (R : Fin 11 → Rule) (V : ℕ → ℕ → ℚ)

/-- Price a terminal payoff on each nonempty history cell. The exit
price is constant across the cell, so the comparison is unnormalized. -/
def exitChecks (d : ℕ) (G : Population n → ℚ) : Prop :=
  ∀ z, weight (exitCell k d z) G ≤
    weight (exitCell k d z) (fun _ => V d (clipped k (4*d) z))

theorem from_zero_conditional (d : ℕ) (hd : d ≤ 11) (h : rowChecks k n R V 0 d)
    (G : Population n → ℚ) (hg : exitChecks k n V d G) :
    avg (fun z => accumulated k R 0 d z * G z) ≤
      (∑ j ∈ range 16, initialWeights k n j * V 0 j) + ownerTail k n * V 0 16 := by
  rw [←price_tail]
  apply le_trans _ (from_zero k n R V d hd h)
  apply weighted_history (exitKey k d)
    _ _ _ (fun z w hw => exit_accumulated k d ((exitKey_eq k d z w).mp hw) R 0)
    (accumulated_nn k n R V 0 d h)
  intro z
  have he : (fun w => exitKey k d w = exitKey k d z) = exitCell k d z :=
    funext fun w => propext (exitKey_eq k d z w)
  rw [he]
  apply le_of_le_of_eq (hg z)
  unfold weight
  apply congrArg avg
  funext w
  by_cases hw : exitCell k d z w
  · simp only [hw,if_true,exit_clipped k d hw]
  simp [hw]

#print axioms from_zero_conditional
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
