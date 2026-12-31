import Uniform2754HighSourceDirections
import Alias29CoverAlias
import Alias29CoverTrail
import Alias29CoverComplete
import Alias29CoverTiles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
structure Pattern where
 route : List Cover.Tile
 order : List ℕ
 degree : ℕ
 bits : ℕ
 deriving DecidableEq
variable {n : ℕ}
variable (k : Fin 3) (x : Ticket) {i h : ℕ}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
