import Uniform2754HighSourceOrbitSeats
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
set_option linter.constructorNameAsVariable false
variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
structure Allocation (n m : ℕ) extends Stages k y n m where
 seat : Fin m → Seat k y n (m-1)
def admission (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket) :=
 ((Masks.ind (0<c)*routeCost k y (c-1) m v.same.plan b)*Masks.ind (Twin.centered p (Event.path k y) z)) +
 (routeCost k y c m v.absent.plan b*Masks.ind (¬Twin.centered p (Event.path k y) z) +
  ∑ j,occupied k y p c (v.used j) (v.seat j) b z)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
