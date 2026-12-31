import Alias29PinAllTable
import Alias29PinChain
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
import Alias29WaveWitness
import Alias29PinLag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {i j : ℕ} {a : Path} {x : ℤ}
def lag (i : ℕ) := min 9 (44-(i+1))
theorem atTarget (f : FrameOf) (k : ℕ) (z : ℤ) :
  f.atSite k (target f k z) (1024+z) := by
 cases e : f.reverse <;> simp only [FrameOf.atSite,orient,target,e,Geometry.same,
  Bool.false_eq_true,↓reduceIte] <;> omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
