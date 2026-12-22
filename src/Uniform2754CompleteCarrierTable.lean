import Uniform2754CompleteFactored
import Uniform2754CompleteFullPrice
import Uniform2754CompleteWave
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

/-- Fixed resolutions for the complete invoice. H is the maximum census
load, including the auxiliary carrier when the prefix uses one. The tier
q and its wave witness f specify the policy independently of H. -/
def carrierTable (H q f s : ℕ) : Grid :=
  fullGrid H (2^512) (2^576*(2^256)^4) (invoiceMenu H q f (2^576) (2^256)) s

theorem carrierTable_base (H q f : ℕ) :
    carrierTable H q f 36 = terminalGrid (2^512) := by
  rfl

theorem carrierTable_step (H q f d : ℕ) (hd : d+4 ≤ 36)
    (z : Rolling.Census) (hz : z.load ≤ H) :
    carrierTable H q f d z =
      roundAbove (factored H d (reuseGrid H (carrierTable H q f (d+4))) (rankGrid (2^576))
        (slotGrid (2^256) CompletePolicy.defaultBudget q f (CompletePolicy.defaultPolicy q)) z)
        ((2^576*(2^256)^4) * laneDen H (decide (d=32))) := by
  have e : (36-d)/4 = (36-(d+4))/4+1 := by omega
  unfold carrierTable fullGrid
  rw [e,gridFrom,nextGrid,invoiceMenu,menuValue,factored_eq (slot_penalty _ _ _ _) _ _ _ _ hz]

theorem fullPrice_table (H q f s i : ℕ) :
    fullPrice H q f (2^512) (2^576) (2^256) s i = degreeNum (carrierTable H q f s) i := rfl

#print axioms carrierTable_step

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
