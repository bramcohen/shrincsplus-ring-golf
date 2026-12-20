import Uniform2754IncompletePrefixWrapMirror
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

theorem countOriented (r : Bool) (s : ℤ) (x y i n : ℕ) :
    residueCount n (orient r s y (i+n) - size n * orient r s x i) = wraps x n y := by
  rw [residueWrap]
  cases r
  · congr 1
    simp only [orient,Bool.false_eq_true,if_false,size_add]
    ring
  rw [←residueMirror n ((y:ℤ) - size n * x)]
  congr 1
  simp only [orient,if_true,size_add]
  ring

theorem frameCount {f : FrameOf} {x y : Site} {i n : ℕ} {u v : ℤ}
    (first : f.atSite i x u) (last : f.atSite (i+n) y v) :
    wraps x.val n y.val = residueCount n (v - size n * u) := by
  rw [←countOriented f.reverse f.site.val x.val y.val i n]
  apply residueSame
  unfold FrameOf.atSite Geometry.same at first last
  unfold Geometry.same
  rw [Int.sub_emod,Int.sub_emod v,Int.mul_emod,Int.mul_emod (size n) u,first,last]

#print axioms frameCount
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
