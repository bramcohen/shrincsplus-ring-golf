import Alias29PinReuse
import Alias29PinChain
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
import Alias29WaveWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
variable {f : FrameOf} {a w : Path} {i j h : ℕ} {x : ℤ} {y : Site}
theorem markerParent (e : f.atSite j y (1024+x)) (l : 0 ≤ x) (u : x < size j) :
  ∃ b : Site, reaches f.site.val j b.val ∧ AliasSite y b := by
 let s := size j*f.site.val + (if f.reverse then size j-1-x else x)
 let b : Site := ⟨(s%2049).toNat,by omega⟩
 refine ⟨b,⟨if f.reverse then size j-1-x else x,by split <;> omega,by split <;> omega,?_⟩,?_⟩
 · change Geometry.same s ((s%2049).toNat:ℤ)
   unfold Geometry.same;omega
 cases c : f.reverse
 · left
   simp only [FrameOf.atSite,orient,c,Bool.false_eq_true,↓reduceIte,Geometry.same,b,s] at e ⊢
   omega
 right
 simp only [FrameOf.atSite,orient,c,↓reduceIte,Geometry.same,b,s] at e ⊢
 omega
theorem nextSibling (w : Path) (i h : ℕ) :
  ∃ z, size (h+1) ≤ z ∧ z < 2*size (h+1) ∧
    (frame w i).atSite (h+1) (Sibling w (i+1+h)) z := by
 obtain ⟨z,l,u,v⟩ := positionCone w i h
 let f := frame w i
 obtain ⟨b,e⟩ : ∃ b, f.turnBit b = !(w.dir (i+1+h)) := by
  cases c : f.reverse
  · exact ⟨!(w.dir (i+1+h)),by simp [FrameOf.turnBit,c]⟩
  · exact ⟨w.dir (i+1+h),by simp [FrameOf.turnBit,c]⟩
 have t := f.stepSite v b
 rw [e] at t
 have r := bitNat b
 unfold bit at r
 rw [size_succ]
 exact ⟨2*z+b.toNat,by omega,by omega,t⟩
theorem nestedCone (m : markAt a w (i+1+h) j x) (small : x < size j) :
  ∃ z, size (h+1+j) ≤ z ∧ z ≤ 2*size (h+1+j) ∧
    (frame w i).atSite (h+1+j) (a.site (i+1+(h+1+j))) (1024+z) := by
 obtain ⟨b,r,c⟩ := markerParent m.2.2 m.1 small
 obtain ⟨s,l,u,v⟩ := nextSibling w i h
 let f := frame w i
 have p := FrameOf.reachFrom v (orientReach f.reverse f.site.val (h+1) r)
 obtain ⟨z,lo,hi,e⟩ := centeredBefore p l u
 change AliasSite (a.site (i+1+h+1+j)) b at c
 rw [show i+1+h+1+j=i+1+(h+1+j) by omega] at c
 change Geometry.same z (orient (frame w i).reverse _ _ _) at e
 cases d : (frame w i).reverse <;> rcases c with c|c
 all_goals
  simp only [FrameOf.atSite,orient,d,Bool.false_eq_true,↓reduceIte,Geometry.same,f] at e c ⊢
  first | exact ⟨z,lo,hi.le,by omega⟩ | exact ⟨z+1,by omega,by omega,by omega⟩
#print axioms nestedCone
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
