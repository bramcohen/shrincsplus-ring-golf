import Uniform2754OutsideTripleWindowRate
import Uniform2754OutsideTripleRepairIID
import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleExceptionPin
import Uniform2754OutsideTripleDepleteTable
import Uniform2754OutsideTripleDepleteProbe
import Uniform2754OutsideTripleHeterogeneous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open Repair
def retained (k : Fin 3) (t : ℕ) (x : Ticket) :=
 ((draw k x).1.1,(draw k x).2,
  (fun i : Fin 44 => if i.val < t-10 ∨ t+21 ≤ i.val then (draw k x).1.2 i else false),
  (Event.path k x).site (t+21))
variable {k : Fin 3} {t s n : ℕ} {r x y : Ticket} {e : Token}
theorem keep (h : same k s x y) (lo : t-10 ≤ s) (hi : s+22 ≤ t+21) (endp : t+21 ≤ 44) :
  retained k t x = retained k t y := by
 have finish (u : ℕ) (hu : s+22 ≤ u) (u44 : u ≤ 44) :
   (Event.path k x).site u = (Event.path k y).site u := by
  induction u, hu using Nat.le_induction with
  | base => exact h.2
  | succ u hu ih =>
    have b : (Event.path k x).dir u = (Event.path k y).dir u :=
     h.1.2.2 ⟨u,by omega⟩ (Or.inr hu)
    rw [Path.follows,Path.follows,ih (by omega),b]
 refine Prod.ext h.1.1 (Prod.ext h.1.2.1 (Prod.ext ?_ (finish _ hi endp)))
 funext i
 dsimp only [retained]
 split
 · exact h.1.2.2 i (by omega)
 rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
