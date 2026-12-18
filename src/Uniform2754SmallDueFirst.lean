import Uniform2754OrdinaryHistoryProbePickBandsBreach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
def positivePart (L : Local H) : Local H := fun i j g => max 0 (L i j g)
def onlyPaid (L : Local H) : Local H := fun i j g => if j then L i true g else 0

theorem chargeKept (u b k : ℕ) (x : Bits 4) (L : Local H) (i j : Bool) (g : H → Status) :
    keepFee u b k (stencil b x) defer (fun _ => L) i j g ≤
      linear u b x defer (positivePart L) i j g := by
  unfold linear advanceFee keepFee jointSum
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold History2754Arrival.kept quoteWord positivePart
  split
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (nonnegAvg _)
  exact mul_nonneg (nonnegAvg _) (le_max_left ..)

theorem breachEq (u k : ℕ) (b : Fin 11) (d : Fin 4) (C : RowCost H)
    (g : H → Status) (f : Fin 4 → Bool) :
    breach u k b d C 4 g f =
    keepFee u b.val k f defer (fun _ => onlyPaid (keptRoll u k d C (7-(b.val+1)))) false false g := by
  rw [keepFee,←add_sum_erase _ _ (mem_univ ∅),breach,if_pos rfl]
  have zero : paid false ∅ = false := by simp [paid]
  rw [zero]
  symm
  refine (congrArg (· + _) (show _ = (0:ℚ) from ?_)).trans ?_
  · simp [jointSum,History2754Arrival.kept,quoteWord,onlyPaid]
  rw [zero_add]
  apply sum_congr rfl
  intro m hm
  have pay : paid false m = true := by simp [paid,nonempty_iff_ne_empty.mpr (mem_erase.mp hm).1]
  rw [pay]
  rfl
#print axioms breachEq
#print axioms chargeKept
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
