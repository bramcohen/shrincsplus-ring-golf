import Alias29PinFlexClub
import Alias29PinQuiet
import Alias29WaveGaps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def options (J j n : ℕ) : Finset ℤ :=
 (Icc 0 (size j/2)).filter (fun x => Wave.amount 512 10 j x - 2^(9-J) = n)
def inGroup (a w : Path) (i J j n : ℕ) :=
 ∃ x ∈ options J j n,a.site (i+1+j)=target (frame w i) j x
theorem inGroup.hit {a : Path} {i J j n : ℕ} (e : inGroup a w i J j n) :
  ∃ x,0 ≤ x ∧ x ≤ size j/2 ∧ (frame w i).atSite j (a.site (i+1+j)) (1024+x) := by
 obtain ⟨x,h,r⟩ := e
 obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp h).1
 exact ⟨x,l,u,r.symm ▸ atTarget _ _ _⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
