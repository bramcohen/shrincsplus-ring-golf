import Uniform2754HighSourceWindow
import Uniform2754HighSourceConditional
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity
import Alias29CoverComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
def stableUntil (k : Fin 3) (r t : ℕ) (H : Ticket → Prop) :=
 ∀ x (b : Bits (min 11 (t-r))), H x →
   H (Window.rewriteBits k (t-min 11 (t-r)) x b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
