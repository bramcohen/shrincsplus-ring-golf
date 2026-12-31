import Uniform2754HighSourceOrbitTight
import Uniform2754HighSourceOrbitOwners
import Uniform2754HighSourceRule
import Alias29ContactsPairAverage
import Uniform2754HighSourceHand
import Uniform2754HighSourceOrbitFloor
import Uniform2754HighSourceOrbitReceipts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000
variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ)
abbrev base := tight s (firstFrame k y i) k (i+1)
variable {n : ℕ} {hn : 3≤n} {hi : i<44} (x : Bucket 3) (b : Bucket n)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
