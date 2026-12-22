import Uniform2754CompleteLaneNum
import Uniform2754CompleteRoll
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

abbrev Grid := Rolling.Census → ℕ
abbrev MenuGrid := Rolling.Census → CarrierAccept.Shape → ℕ

def rationalGrid (Q : ℕ) (T : Grid) : Rolling.Table := fun p => (T p : ℚ) / Q

def rationalMenu (Q : ℕ) (W : MenuGrid) := fun p σ => (W p σ : ℚ) / Q

def rollNum (n d : ℕ) (W : MenuGrid) (T : Grid) (P : Finset Rolling.Census)
    (z : Rolling.Census) :=
  ∑ p ∈ P, T p * ∑ σ ∈ candidateRows d p z, W p σ * laneNum n (decide (d=32)) σ p z

theorem rollNum_eq (n d Q R : ℕ) (W : MenuGrid) (T : Grid) (P : Finset Rolling.Census)
    (z : Rolling.Census) (hq : 0 < Q) (hr : 0 < R) (hp : ∀ p ∈ P, p.load ≤ n) :
    (rollNum n d W T P z : ℚ) =
      sparseRoll d (rationalMenu R W) (rationalGrid Q T) P z *
        (Q * R * (laneDen n (decide (d=32)) : ℚ)) := by
  have hq' : (0:ℚ) < Q := by exact_mod_cast hq
  have hr' : (0:ℚ) < R := by exact_mod_cast hr
  simp only [rollNum,sparseRoll,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun p h => sum_congr rfl fun σ _ => ?_
  have nn : 0 ≤ rationalMenu R W p σ := by unfold rationalMenu;positivity
  rw [laneNum_eq _ _ _ _ _ (hp p h),rowPay,max_eq_left nn,rationalMenu,rationalGrid]
  field_simp

#print axioms rollNum_eq

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
