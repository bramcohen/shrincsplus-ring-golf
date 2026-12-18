import Uniform2754HighSourceFees
import Alias29CoverComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def releaseFrame (w : Path) (i r : ℕ) : FrameOf := ⟨w.site r,!(w.dir i)⟩
def siblingFrame (w : Path) (i : ℕ) : FrameOf := ⟨Sibling w i,!(w.dir i)⟩

theorem combineFrames {f g : FrameOf} {a j : ℕ} {s : Site} {x y : ℤ}
    (rev : f.reverse=g.reverse) (c : f.atSite a g.site x) (d : g.atSite j s y) :
    f.atSite (a+j) s (size j*x+y) := by
  have h : orient f.reverse f.site.val s.val (a+j) =
      size j * orient f.reverse f.site.val g.site.val a +
      orient g.reverse g.site.val s.val j := by
    simp only [orient,size_add,rev]
    split <;> ring
  unfold FrameOf.atSite Geometry.same at *
  rw [h,Int.add_emod,Int.mul_emod,c,d,←Int.mul_emod,←Int.add_emod]

theorem siblingSuffix (w : Path) (i r : ℕ) (time : r ≤ i+1) :
    ∃ h : ℕ, h<2^(i+1-r) ∧ (0 < i+1-r → 0<h) ∧
      (releaseFrame w i r).atSite (i+1-r) (Sibling w i) ((h:ℤ)-1) := by
  by_cases e : r=i+1
  · subst r
    rw [Nat.sub_self]
    refine ⟨0,by decide,by omega,?_⟩
    unfold releaseFrame
    rw [Path.follows]
    cases b : w.dir i <;>
      simp [FrameOf.atSite,releaseFrame,orient,Sibling,b,step,size,Geometry.same] <;> omega
  let f := releaseFrame w i r
  have t : f.atSite 0 (w.site r) 0 := f.zeroSite
  have reach := FrameOf.reachFrom t
    (orientReach f.reverse f.site.val 0 (tapeReach w.site w.dir w.follows r (i-r)))
  rw [Nat.add_sub_of_le (show r ≤ i by omega),zero_add] at reach
  obtain ⟨u,p,q,z⟩ := reach
  rw [mul_zero,zero_add] at z
  have site : f.atSite (i-r) (w.site i) u := z.symm
  have step := f.stepSite site false
  have b : f.turnBit false = !(w.dir i) := by
    simp [f,releaseFrame,FrameOf.turnBit]
  rw [b,Bool.toNat_false] at step
  rw [show i+1-r=i-r+1 by omega]
  refine ⟨2*u.toNat+1,?_,by omega,?_⟩
  · have : u.toNat<2^(i-r) := by
      have v : (u.toNat:ℤ)<2^(i-r) := by rw [Int.toNat_of_nonneg p];exact q
      exact_mod_cast v
    rw [pow_succ]
    omega
  rw [show ((2*u.toNat+1:ℕ):ℤ)-1=2*u+(↑(0:ℕ):ℤ) by push_cast;omega]
  exact step
#print axioms siblingSuffix
#print axioms combineFrames
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
