import Alias29PinLag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
variable {a w : Path} {i j h g : ℕ} {x y : ℤ}

theorem strictBefore {n : ℕ} (r : reaches x n y)
    (hx : size j < x) (h : x < 2*size j) :
    ∃ z, size (j+n) < z ∧ z < 2*size (j+n) ∧ Geometry.same z y := by
  obtain ⟨v,l,u,e⟩ := r
  have p : 0 < size n := by have := size_pos n; omega
  have low := Int.mul_lt_mul_of_pos_left hx p
  have high := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ 2*size j by omega) p.le
  rw [Int.mul_add,Int.mul_left_comm] at high
  rw [size_add,Int.mul_comm]
  exact ⟨_,by omega,by omega,e⟩

theorem strictlyNested (m : markAt a w (i+1+h) j x) (small : x < size j)
    (avoid : ¬(frame w i).atSite (h+1) (Sibling w (i+1+h)) (size (h+1))) :
    ∃ z, size (h+1+j) < z ∧ z ≤ 2*size (h+1+j) ∧
      (frame w i).atSite (h+1+j) (a.site (i+1+(h+1+j))) (1024+z) := by
  obtain ⟨b,r,c⟩ := markerParent m.2.2 m.1 small
  obtain ⟨s,l,u,v⟩ := nextSibling w i h
  have lt : size (h+1) < s := lt_of_le_of_ne l (fun eq => avoid (eq.symm ▸ v))
  let f := frame w i
  have p := FrameOf.reachFrom v (orientReach f.reverse f.site.val (h+1) r)
  obtain ⟨z,lo,hi,e⟩ := strictBefore p lt u
  change AliasSite (a.site (i+1+h+1+j)) b at c
  rw [show i+1+h+1+j=i+1+(h+1+j) by omega] at c
  change Geometry.same z (orient (frame w i).reverse _ _ _) at e
  cases d : (frame w i).reverse <;> rcases c with c|c
  all_goals
    simp only [FrameOf.atSite,orient,d,Bool.false_eq_true,↓reduceIte,Geometry.same,f] at e c ⊢
    first | exact ⟨z,lo,hi.le,by omega⟩ | exact ⟨z+1,by omega,by omega,by omega⟩

theorem overlapEdge (first : markAt a w i g y) (bound : g ≤ 8)
    (second : markAt a w (i+1+h) j x) (small : x < size j) (early : h+1+j ≤ 8) :
    g = h+1+j ∧ y = size g ∧
    (frame w i).atSite (h+1) (Sibling w (i+1+h)) (size (h+1)) := by
  obtain ⟨z,d,e,r⟩ := nestedCone second small
  have c := coexist (a:=a) (i:=i+1) first.2.2 r
  obtain ⟨eq,edge,_⟩ := (laterMarker bound first.1 first.2.1 d e c).resolve_right (by omega)
  refine ⟨eq,edge,?_⟩
  by_contra avoid
  obtain ⟨b,l,u,v⟩ := strictlyNested second small avoid
  have k := coexist (a:=a) (i:=i+1) first.2.2 v
  have t := laterMarker bound first.1 first.2.1 l.le u k
  omega
#print axioms overlapEdge
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
