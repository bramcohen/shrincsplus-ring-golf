import Alias29CoverTrail
import Alias29CoverComplete
import Alias29PinChain
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
theorem excludeMark {y z r : ℤ} {n j : ℕ}
  (lo : -(r+1)*size n  <  z) (hi : z  <  (r+1)*size n)
  (reach : reaches z j y) (mark : alt 0 (size j) y)
  (age : (r+1)*size (n+j)  ≤  1024) : False := by
 obtain ⟨u,h,k,c⟩ := reach
 have po : 0 ≤ size j := (size_pos j).trans' (by decide)
 have a := Int.mul_le_mul_of_nonneg_left (show -(r+1)*size n+1  ≤  z by omega) po
 have b := Int.mul_le_mul_of_nonneg_left (show z+1  ≤  (r+1)*size n by omega) po
 rw [Int.mul_add,Int.mul_one,Int.neg_mul,Int.mul_neg,Int.mul_comm (size j) ((r+1)*size n),
  Int.mul_assoc,←size_add] at a
 rw [Int.mul_add,Int.mul_one,Int.mul_comm (size j) ((r+1)*size n),Int.mul_assoc,←size_add] at b
 exact altExclusion c (by omega) (by omega) mark
theorem nearSibling (a w : Path) {s i r : ℕ} (hs : s ≤ i)
  (rel : Released a w s r) (rev : Bool) :
  ∃ z : ℤ, -((r:ℤ)+1)*size (i+1-s) < z ∧ z < ((r:ℤ)+1)*size (i+1-s) ∧
    Geometry.same z (orient rev (Sibling w i).val (a.site (i+1)).val 0) := by
 obtain ⟨d,k,_,lo,hi⟩ := rel
 have e : reaches (w.site s).val (i+1-s) (Sibling w i).val := by
  rw [show i+1-s=i-s+1 by omega,oneStep]
  have u := tapeReach w.site w.dir w.follows s (i-s)
  rw [Nat.add_sub_of_le hs] at u
  refine ⟨_,_,u,bitNat (!(w.dir i)),?_⟩
  simp [Sibling,step,child,Geometry.same]
 have v := tapeReach a.site a.dir a.follows s (i+1-s)
 rw [Nat.add_sub_of_le (show s ≤ i+1 by omega)] at v
 have m := tapeGap (FrameOf.reachFrom (show Geometry.same (a.site s).val ((w.site s).val+d:ℤ) by
  unfold Geometry.same at *;omega) v) e
 rw [add_sub_cancel_left] at m
 obtain ⟨z,f,g,h,_⟩ := gapBound m lo hi
 rw [Int.neg_mul] at g ⊢
 cases rev
 · exact ⟨z,g,h,by simpa [orient,size] using f⟩
 · refine ⟨-z,by omega,by omega,?_⟩
   simp [orient,size,Geometry.same] at *
   omega
#print axioms nearSibling
theorem markerAge {a w : Path} {s i r j : ℕ} {x : ℤ} {rev : Bool} (hs : s ≤ i)
  (rel : Released a w s r)
  (m : FrameOf.marker ⟨Sibling w i,rev⟩ (unitTape a) (i+1) j x ()) :
  1024 < ((r:ℤ)+1)*size (i+1-s+j) := by
 obtain ⟨z,l,h,k⟩ := nearSibling a w hs rel rev
 have e := orientReach rev (Sibling w i).val 0 (tapeReach a.site a.dir a.follows (i+1) j)
 rw [Nat.zero_add] at e
 exact lt_of_not_ge fun bad => excludeMark l h (FrameOf.reachFrom k.symm e)
  ⟨x,m.1,m.2.1,m.2.2.symm⟩ bad
#print axioms markerAge
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
