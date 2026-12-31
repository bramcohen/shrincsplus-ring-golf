import Uniform2754OutsideTripleHeterogeneous
import Uniform2754OutsideTripleRepairGreedy
import Alias29ContactsReturn
import Uniform2754OutsideTripleRepairBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r x : Ticket}
 {i : Fin n} {W : Bucket n → ℚ} {Q : ℚ}
theorem emptyHistory (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) :
 mass W (realizes k t r []) = ∑ a,W a := by simp [mass,realizes]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
