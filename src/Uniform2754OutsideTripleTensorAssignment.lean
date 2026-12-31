import Uniform2754OutsideTripleTensor
import Uniform2754OutsideTripleHistoricalGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {n m : ℕ} (k : Fin 3) (r : Ticket) (P : Fin m → Ticket → Prop) (v : Fin m ↪ Fin n)
def serves (z : Fin n → Terminal) :=
 Guard (fun h => realize (z h).1 (z h).2) (Event.terminal k r)
theorem serves_iff (a : Bucket n) :
  serves k r (tag k ∘ a) ↔ guardEvent k n a r := by
 simp only [serves,Function.comp_apply,readTag,guardEvent,Function.comp_def]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
