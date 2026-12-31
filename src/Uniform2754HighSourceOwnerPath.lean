import Uniform2754HighSourceHand
import Uniform2754HighSourceRule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Fin 3} {x : Ticket} {i j : ℕ} {u : Site} {t : Fin 46} {a y z : Ticket}
def walk (p : Site) (w : Ticket) (start : ℕ) : ℕ → Site
 | 0 => p
 | h+1 => step (walk p w start h) (Event.turn w (start+h))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
