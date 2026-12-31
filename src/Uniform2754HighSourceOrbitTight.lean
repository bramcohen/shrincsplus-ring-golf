import Uniform2754HighSourceOrbitOwners
import Uniform2754HighSourceRule
import Alias29ContactsPairAverage
import Uniform2754HighSourceHand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck Paths PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable (s : Shape) (f : FrameOf) (k : Fin 3) (t : ℕ)
def right (x : Ticket) := marker f k t s.b (1024+size s.b) x
def tight : Prefix s f k t where
 A := (starts s f k t).A
 B := (starts s f k t).B
 C := fun x => right s f k t x ∧ Event.turn x (t+s.b)=f.turnBit false
 atA := (starts s f k t).atA
 atB := (starts s f k t).atB
 atC := fun x h => spent s f k t x h.1 h.2
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
