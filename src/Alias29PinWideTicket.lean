import Alias29PinFlexWindow
import Alias29PinFlexExclude
import Alias29WaveLongScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {u b : ℕ} {key : X → Fin u} {U V : Finset X} {v : Status} {M N : ℚ}
structure Ticket where
 d : Fin 4
 j : ℕ
 n : ℕ
 small : j ≤ 8
deriving DecidableEq
def Ticket.keeps (c : Ticket) (s : ℕ) (a w : Path) :=
 inGroup a w (s+c.d.val) 8 c.j c.n
def Ticket.rate (c : Ticket) (u b : ℕ) (v : Status) :=
 startCost u b (4*b+c.d.val) c.j v
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
