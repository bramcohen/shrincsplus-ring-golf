import Uniform2754CompleteLevelSum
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

theorem degreeSum (k : ℕ) (T : Rolling.Table) :
    degreeRate k T = ∑ p ∈ level k, levelWeight k p * T p := by
  induction k generalizing T with
  | zero =>
    have empty : level 0 = {⟨0,0,0,0,0⟩} := by
      ext ⟨_,_,_,_,_⟩
      simp [memLevel,Rolling.Census.load]
      tauto
    simp [degreeRate,empty,levelWeight,divisor,Colors.scale]
  | succ k ih =>
    rw [degreeRate,ih]
    simp only [rise,mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl (fun l hl => sum_bumped k T l hl)).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_mul,← sum_div,← mul_sum,← Nat.cast_sum,totalAmount,(memLevel _ _).mp hp,
      Nat.cast_add,Nat.cast_one,mul_div_cancel_right₀ _ (by positivity)]

#print axioms degreeSum

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
