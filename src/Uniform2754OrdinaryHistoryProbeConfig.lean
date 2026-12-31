import Uniform2754OrdinaryHistoryProbeEarn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
structure Config (j : ℕ) (b : Bool) where
 U : Finset Probe
 T : Finset Probe
 W : Probe → ℚ
 unit : ∀ q ∈ U,1 ≤ W q
 legal : ∀ q ∈ U,selected j b q
 specific : ∀ q ∈ T,selected j b q
namespace Config
variable {j : ℕ} {b : Bool} (S : Config j b) (k : Fin 3) (r : Ticket)
end Config
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
