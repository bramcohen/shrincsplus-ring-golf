import Uniform2754CompleteUnique
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

def rowPay (d : ℕ) (W : Rolling.Census → CarrierAccept.Shape → ℚ) (p z : Rolling.Census) (σ : CarrierAccept.Shape) :=
  max (W p σ) 0 * Rolling.lane (decide (d=32)) (unitOf σ) p z

theorem entryRows (n d : ℕ) (W : Rolling.Census → CarrierAccept.Shape → ℚ) (p z : Rolling.Census) :
    Rolling.entry ((binTable n W).step d) p z =
      ∑ σ ∈ (shapesUpTo n).toFinset, rowPay d W p z σ := by
  rw [List.sum_toFinset _ (shapesUnique n)]
  simp only [Rolling.entry,Supply.step,binTable,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ _
  rw [Function.comp_apply,Function.comp_apply,laneScale]
  simp [CarrierAccept.rowBlock,unitOf,CarrierAccept.massOf,shapeOf,rowPay]

theorem sparseRows (n d : ℕ) (W : Rolling.Census → CarrierAccept.Shape → ℚ) (p z : Rolling.Census)
    (R : Finset CarrierAccept.Shape)
    (cover : ∀ σ ∈ shapesUpTo n, rowPay d W p z σ ≠ 0 → σ ∈ R)
    (valid : ∀ σ ∈ R, shapeValid σ) :
    Rolling.entry ((binTable n W).step d) p z ≤ ∑ σ ∈ R, rowPay d W p z σ := by
  rw [entryRows]
  let A := (shapesUpTo n).toFinset
  calc
    _ = ∑ σ ∈ A ∩ R, rowPay d W p z σ := by
      symm
      refine sum_subset inter_subset_left ?_
      intro σ h e
      by_contra u
      exact e (mem_inter.mpr ⟨h,cover σ (List.mem_toFinset.mp h) u⟩)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
      intro σ h _
      obtain ⟨a,b,c⟩ := valid σ h
      exact mul_nonneg (le_max_right _ _) (Rolling.laneNN _
        (show (unitOf σ).valid from ⟨a,b,c,zero_le_one,zero_le_one⟩) _ _)

#print axioms sparseRows

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
