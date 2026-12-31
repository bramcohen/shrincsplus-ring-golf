import Uniform2754HighSourceJointSeats
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
 (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)
def continuationFee :=
 probability (fun x : Bucket 3 => T (fun i => fresh (U i) (x i)))
open Seat
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
