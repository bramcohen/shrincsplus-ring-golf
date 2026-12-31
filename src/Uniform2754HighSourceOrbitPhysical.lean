import Uniform2754HighSourceOrbit
import Uniform2754HighSourceRule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Seat
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
 (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)
def realSeat : Fin 3 → Seat := ![.A,.B,.C]
def booked (g : Fin 6) (x : Bucket 3) :=
 (∀ i,atStop P (realSeat (order g i)) (U i).stop (x (order g i))) ∧
 T (fun i => shown k (U i) (x (order g i)))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
