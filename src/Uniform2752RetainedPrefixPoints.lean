import Uniform2752RetainedPrefixWitness
import Alias29ContactsFrontier

/-! Turn a sibling-frame marker, an ordinary footprint point or
a guard offset into an absolute request before processing tapes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

def absolute (f : FrameOf) (i : ℕ) (z : ℤ) : ℕ :=
  ((if f.reverse then size i * f.site.val + (size i-1) - z
    else z + size i * f.site.val) % 2049).toNat

theorem absolute_lt (f : FrameOf) (i : ℕ) (z : ℤ) : absolute f i z < 2049 := by
  unfold absolute
  omega

theorem absolute_eq (f : FrameOf) (i : ℕ) (z : ℤ) (y : Site) :
    f.atSite i y z ↔ y.val = absolute f i z := by
  unfold FrameOf.atSite Geometry.same Geometry.orient absolute
  cases f.reverse <;> simp only [Bool.false_eq_true,if_true,if_false] <;> omega

def markerPoint (f : FrameOf) (t i : ℕ) (z : ℤ) :=
  atPoint (t+i) (absolute f i (1024+z))

def guardPoint (w : Path) (offset : Site) :=
  atPoint 44 (offset + w.site 44).val

variable {L : Type} (v : L → Path) (l : L)

def familyTapes : Tapes L where
  pos l := (v l).site
  dir l := (v l).dir
  follows l := (v l).follows

theorem marker_witness (f : FrameOf) (t i : ℕ) (z : ℤ)
    (hit : f.marker (familyTapes v) t i z l) :
    (markerPoint f t i z).witness (v l) (fun _ => false) :=
  point_witness _ _ _ _ ((absolute_eq f i _ _).mp hit.2.2)

theorem guard_witness (w : Path) (offset : Site)
    (hit : (v l).site 44 - w.site 44 = 0 + offset) :
    (guardPoint w offset).witness (v l) (fun _ => false) := by
  rw [zero_add,sub_eq_iff_eq_add] at hit
  exact point_witness _ _ _ _ (congrArg Fin.val hit)

#print axioms absolute_eq
#print axioms marker_witness
#print axioms guard_witness
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
