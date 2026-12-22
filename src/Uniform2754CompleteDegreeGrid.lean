import Uniform2754CompleteDegree
import Uniform2754CompleteGridSteps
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

def degreeNum (T : Grid) (k : ℕ) :=
  ∑ p ∈ level k, (k.factorial / p.centers.factorial) * T p

theorem degreeGrid {L : ℕ → Rolling.Step} {T : ℕ → Grid} {Q : ℕ}
    (hs : s ≤ 36) (four : s%4=0) (h : Steps n s L (fun d => rationalGrid Q (T d)))
    (k : ℕ) (hk : k ≤ n) :
    degreeRate k (rawTable s L) ≤ (degreeNum (T s) k : ℚ) / Q := by
  rw [degreeSum,degreeNum,Nat.cast_sum,sum_div]
  refine sum_le_sum fun p hp => ?_
  have l := (memLevel _ _).mp hp
  have c : p.centers ≤ k := by unfold Rolling.Census.load at l; omega
  have a := h.cap s le_rfl hs four p (l.le.trans hk)
  have u : 0 < (Colors.scale p : ℚ) := by unfold Colors.scale; positivity
  have v : 0 < (p.centers.factorial : ℚ) := by positivity
  unfold rawTable
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a u.le)
    (by unfold levelWeight; positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_div (Nat.factorial_dvd_factorial c) v.ne']
  simp only [levelWeight,divisor,Nat.cast_mul,rationalGrid,div_eq_mul_inv]
  field_simp

#print axioms degreeGrid

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
