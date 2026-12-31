import Alias29PinWideList
import Alias29PinWideEnroll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {a : H → Path} {q z u : ℕ} {r : H → Run}
def deficient (r : H → Run) (i : Fin 11) (x : Row H i) (d : Fin 4) :=
 ¬hitDigit i.val (fun j => .plain (r j)) x.1 x.2 d
def approved (s q z : ℕ) (D : Fin 4 → Prop) (r : H → Run) (o : H → Option Ticket) :=
 Roster s q z D (univ.filter fun j => r j ≠ .dark) o ∧ ∀ j t,o j=some t → r j=.dark
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
