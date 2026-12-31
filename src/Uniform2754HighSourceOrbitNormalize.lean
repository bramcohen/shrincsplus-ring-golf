import Uniform2754HighSourceOrbitFloor
import Uniform2754HighSourceOrbitReceipts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag n : ℕ} {e : Weights}
 (c : Choices s f k t lag e)
def futureSum := ∑ a,c.w a * continuationFee (c.L a) (c.A a)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
