import Uniform2754OrdinaryHistoryProbeSignedObserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)
variable [DecidableEq X]
def mix : List (ℚ × ℚ) → (ℕ → ℚ) → ℕ → ℚ
 | [],f,i => f i
 | a::L,f,i => a.1 * mix L f i + a.2 * mix L f (i+1)
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
