import Alias29PinAllMatrix
import Alias29PinAllScaled
import Alias29ContactsPairSignedCode
import Alias29PinAllLegs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def degree4 (x : Masks.Mask) := (univ.filter fun i => x i=true).card
def grade8 (d : ℕ) (j : Degree8) :=
 if j.2.1+j.2.2 ≤ 4 then delta8 (fun i => (polyPrice j.1 i:ℚ)) d * merged j.2.1 j.2.2 else 0
def select8 (a b : ℚ) (n i : ℕ) := b^i*a^(n-i)*n.choose i
def terminalPrice8 (d i l : ℕ) :=
 ∑ a ∈ range (i+1),∑ b ∈ range (l+1),
   (i.choose a:ℚ) * l.choose b * grade8 d (l-b,a,b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
