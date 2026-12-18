import Uniform2754ChainRepairGapPartialMove
import Uniform2754ChainRepairGapPartialProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n c u : ℕ} {b : Fin 11} {f : Bits 4} {g : Fin n → Status}
    {m : Mask} {l : Labeling m (Fin n)}

theorem branchFactor (b : Fin 11) (c u : ℕ) (f : Bits 4) (g : Fin n → Status)
    (m : Mask) (V : ℕ → ℚ) (X : Choice → ℚ) (h : Restrict b.val g) :
    (∑ l : Labeling m (Fin n),∑ x : Choices g u b.val f (role l),
      maskFee b c u g (picked x) * V (activeChoices (picked x)).card *
      ∏ j,X (picked x j)) =
    ∑ p : Pick (Fin n), (weight g u b.val p / discount m) *
      V ((atAge b.val g 0).card + load p false + load p true) *
      tallyProduct u b.val n (atAge b.val g 0).card (load p) m f c X := by
  simp_rw [viaBand,sum_mul]
  conv_lhs =>
    arg 2; ext l; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases e : weight g u b.val p=0
  · simp [e]
  have t := allLabels f c X e h m
  rw [Fintype.card_fin] at t
  rw [←t,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [bandCount e h]
  unfold single
  rw [Fintype.prod_sum,mul_sum]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib,←mul_assoc];rfl
#print axioms branchFactor
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
