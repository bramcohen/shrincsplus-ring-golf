import Uniform2754HighSourceOrderedEventOrdStartCount
import Uniform2754HighSourceOrderedEventOrdBinomialCap
import Uniform2754HighSourceOrderedEventOrdLinkEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (n : ℕ)

theorem initial_total : (∑ j ∈ range (n+1), initialWeights k n j) = 1 := by
  simpa only [countPay,mul_one,avgConst] using (initial_avg k n (fun _ => 1)).symm

theorem initial_zero (j : ℕ) (h : n < j) : initialWeights k n j = 0 := by
  simp [initialWeights,binWeight,Nat.choose_eq_zero_of_lt h]

/-- Saturate the owner count at 16. The final coefficient includes
the entire upper tail even when there are more than 16 helpers. -/
def initialPrice (F : ℕ → ℚ) :=
  (∑ j ∈ range 17, initialWeights k n j * F j) +
    (1 - ∑ j ∈ range 17, initialWeights k n j) * F 16

theorem initial_cap (F : ℕ → ℚ) :
    avg (fun z : Population n => F (clipped k 0 z)) = initialPrice k n F := by
  unfold clipped
  rw [initial_avg k n (fun j => F (min 16 j)),countPay,
    cap_sum 16 n _ F (initial_zero k n),initial_total]
  rfl

#print axioms initial_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
