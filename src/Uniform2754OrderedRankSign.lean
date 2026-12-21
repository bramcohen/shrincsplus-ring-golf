import Uniform2754OrderedRankCoefficient
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

theorem flatten (W : RankWord) (F : Run → ℚ) :
    wordProduct W F = ∏ i,F ((W.1++W.2).get i) := by
  have a : (List.ofFn (W.1++W.2).get).map F = (W.1++W.2).map F := by
    rw [List.ofFn_get]
  have b := congrArg List.prod a
  rw [List.map_ofFn,List.prod_ofFn,List.map_append,List.prod_append] at b
  exact b.symm

theorem rankNN (W : RankWord) (m : CarrierFinite.Mask) :
    0 ≤ rankCoeff j σ m W := by
  have eq : wordRow j W m.toFinset = exactRow j (W.1++W.2).get m.toFinset := by
    funext w
    simp only [wordRow,flatten,exactRow]
  unfold rankCoeff wordRank
  rw [eq,←targetMean,flatten]
  refine div_nonneg (mul_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · unfold avg
    refine div_nonneg (sum_nonneg fun y _ => ?_) (Nat.cast_nonneg _)
    unfold Contacts.Masks.ind
    split <;> norm_num
  · refine prod_nonneg fun i _ => ?_
    unfold runPart
    split <;> positivity

#print axioms rankNN
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
