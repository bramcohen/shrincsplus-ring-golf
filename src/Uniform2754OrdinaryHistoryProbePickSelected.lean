import Uniform2754OrdinaryHistoryProbePickAuction
import Uniform2754OrdinaryHistoryProbePickRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
 {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
 {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}
variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
 {g : H → Status} {M A N : H → ℚ}
def offerAt (u : ℕ) (g : H → Status) (d : Fin 4) (M N : H → ℚ)
    (root : Option H) (score : H → ℕ) (j : H) (o : Option Wide.Ticket) (y : Bool) :=
 M j * (if root=some j then rootRate u (g j) d o y
   else scoreRate u (g j) d root.isSome (score j) o y) / N j
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
