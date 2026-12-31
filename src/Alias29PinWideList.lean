import Alias29PinWidePart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {a : H → Path} {s q z : ℕ}
def requests (s q z : ℕ) (D : Fin 4 → Prop) :
    List (Fin 4) → Finset H → (H → Option Ticket) → Prop
 | [],_,o => o=fun _ => none
 | d::ds,A,o =>
   if D d then ∃ V t b, Disjoint A V ∧ Part s q z d A.card V t ∧
    requests s q z D ds (A ∪ V) b ∧ o=(fun j => if j ∈ V then some (t j) else b j)
   else requests s q z D ds A o
def Roster (s q z : ℕ) (D : Fin 4 → Prop) (A : Finset H) (o : H → Option Ticket) :=
 requests s q z D [0,1,2,3] A o
def meets (a : H → Path) (w : Path) (s : ℕ) (o : H → Option Ticket) :=
 ∀ k t,o k=some t → Models (a k) w s .dark ∧ t.keeps s (a k) w
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
