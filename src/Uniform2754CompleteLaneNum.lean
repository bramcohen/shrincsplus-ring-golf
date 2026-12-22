import Uniform2754CompleteRelease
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

def laneDen (n : ℕ) (e : Bool) := 3^n * radix e ^ n

def laneNum (n : ℕ) (e : Bool) (σ : CarrierAccept.Shape) (p z : Rolling.Census) :=
  ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
    reuseNum n p j l * advanceNum n e σ p z j l

theorem laneDen_pos (n : ℕ) (e : Bool) : 0 < laneDen n e := by
  have h := radix_pos e
  unfold laneDen
  positivity

theorem laneNum_eq (n : ℕ) (e : Bool) (σ : CarrierAccept.Shape) (p z : Rolling.Census)
    (hp : p.load ≤ n) : (laneNum n e σ p z : ℚ) =
      Rolling.lane e (unitOf σ) p z * laneDen n e := by
  simp only [laneNum,Rolling.lane,Nat.cast_sum,Nat.cast_mul,sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [reuseNum_eq _ _ _ _ hp,advanceNum_eq _ _ _ _ _ _ _ hp]
  simp only [laneDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

#print axioms laneNum_eq

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
