import Uniform2754CompleteCarrierTable
import Uniform2754ChainOrderedProofNativeExtraFull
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

open _root_.Alias29.FastEnd

/-- The extended memo covers the extra carrier for ordered prefixes at
load 28. Its lookup agrees with the original scalar formula at every load. -/
def terminalCache (Q : ℕ) (p : Rolling.Census) :=
  if p = Rolling.terminal p.centers p.b then
    roundAbove ((Extra.result p.centers p.b).toNat * Q) (endDen p.centers p.b)
  else 0

theorem terminal_cache (Q : ℕ) : terminalCache Q = terminalGrid Q := by
  funext p
  simp only [terminalCache,terminalGrid,Extra.resultEq]

theorem carrierTable_cached (H q f : ℕ) :
    carrierTable H q f 36 = terminalCache (2^512) := by
  rw [terminal_cache,carrierTable_base]

#print axioms carrierTable_cached

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
