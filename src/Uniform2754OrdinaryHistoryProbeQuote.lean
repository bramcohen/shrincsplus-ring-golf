import Uniform2754OrdinaryHistoryProbeFactors
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
structure MomentRule (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) where
 U : Finset Probe
 W : Probe → ℚ
 F : Factors
 legal : ∀ q ∈ U,selected j b q
 unit : ∀ q ∈ U,1 ≤ W q
 localPay : ∀ a,rewarded k j r b W U a ≤ F.amount k a
variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : MomentRule k j r b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
