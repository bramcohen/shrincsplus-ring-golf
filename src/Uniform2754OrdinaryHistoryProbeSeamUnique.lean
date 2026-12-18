import Uniform2754OrdinaryHistoryProbeSeamDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

def square (w : Path) : FrameOf := ⟨w.site 36,false⟩
variable {a w : Path} {n m : ℕ}
theorem identify (e : frontier w n (a.site (36+n))) :
    ∃ x,(square w).marker (unitTape a) 36 n x () := by
  obtain ⟨b,⟨x,l,h,r⟩,v⟩ := e
  have dot (z : ℤ) (lo : 0 ≤ z) (hi : z ≤ size n)
      (p : Geometry.same ((a.site (36+n)).val:ℤ) (size n*(w.site 36).val + (1024 + z))) :
      (square w).marker (unitTape a) 36 n z () := by
    refine ⟨lo,hi,?_⟩
    change Geometry.same (orient false (w.site 36).val (a.site (36+n)).val n) (1024+z)
    simp only [Geometry.same,orient,Bool.false_eq_true,if_false] at *
    omega
  rcases v with v|v
  · refine ⟨x,dot x l h.le ?_⟩
    unfold Geometry.same at *
    omega
  refine ⟨x+1,dot _ (by omega) (by omega) ?_⟩
  unfold Geometry.same at *
  omega

theorem unique (e : frontier w n (a.site (36+n))) (g : frontier w m (a.site (36+m)))
    (lo : n ≤ 9) (hi : m ≤ 9) : n=m := by
  obtain ⟨x,h⟩ := identify e
  obtain ⟨y,k⟩ := identify g
  exact (FrameOf.oneMark h k lo hi).1

theorem noCenter (e : frontier w n (a.site (36+n))) (lo : n ≤ 9) :
    a.site 36 ≠ w.site 36 := by
  intro h
  obtain ⟨b,⟨z,lz,uz,ez⟩,hy⟩ := e
  obtain ⟨i,li,ui,ei⟩ := tapeReach a.site a.dir a.follows 36 n
  rw [h] at ei
  have b := size_mono lo
  change _ ≤ 512 at b
  apply aliasSeparated hy (z:=i-z) _ (by omega) (by omega)
  unfold Geometry.same at *
  omega

#print axioms unique
#print axioms noCenter
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
