import Uniform2754OrdinaryHistoryProbeWeighted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable (k : Fin 3) (j : ℕ) (r : Ticket)
structure Hybrid (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) extends MomentRule k j r b where
 T : Finset Probe
 specific : ∀ q ∈ T,selected j b q
 cost : Finset Probe → Factors
 exactFee : ∀ A ⊆ T,∀ a,F.amount k a * Masks.ind (noHits k j r a A) = (cost A).amount k a
variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : Hybrid k j r b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
