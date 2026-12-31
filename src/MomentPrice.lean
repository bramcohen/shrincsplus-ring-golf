import RootPrefixGeometry
import RootJoint
import RootGate
import Mathlib
import RootAssembleLift
import RootFitsModel
import RootFitsLayout
import RootEarlyBind
import RootCountSingle
import RootDecode
import ByOwner
import TrioPath
import RootGamePositions
import RootIntegrationDecode
import High
namespace Short2755.Primary.RootGame.Moment
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
def cut (b x : ℚ) := min x (2*b)
def fee (b x : ℚ) := x - cut b x + (cut b x)^2/(4*b)
theorem optimalAt {b x y : ℚ} (hb : 0 < b) (h : y ≤ x) :
  fee b x ≤ x-y+y^2/(4*b) := by
 unfold fee cut
 rcases le_total x (2*b) with lo|hi
 · rw [min_eq_left lo]
   have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4*b-x-y by linarith)
   field_simp
   nlinarith
 · rw [min_eq_right hi]
   field_simp
   nlinarith [sq_nonneg (2*b-y)]
theorem nonneg {b : ℚ} (hb : 0 < b) (x : ℚ) : 0 ≤ fee b x :=
 add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by positivity)
variable {A J : Type} [Fintype A] [Fintype J]
end
end Short2755.Primary.RootGame.Moment
