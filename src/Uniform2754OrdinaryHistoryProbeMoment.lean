import Uniform2754OrdinaryHistoryProbeFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)
def rewarded (W : Probe → ℚ) (U : Finset Probe) (a : Ticket) :=
 if probe k j r a (.early j b) then 0 else
  ∏ q ∈ U,if probe k j r a q then W q else 1
variable (W : Probe → ℚ) (U : Finset Probe)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
