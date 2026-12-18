import Alias29PinLag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {a w : Path} {i j s : ℕ} {x : ℤ}
theorem nextActive (e : event a w s ≠ .silent) :
    a.site (s+1)=w.site (s+1) ∨ Released a w (s+1) 2 := by
  have h : (event a w s).live=true ∨ (event a w s).out=true := by
    cases z : event a w s <;> simp [Event.live,Event.out,z] at e ⊢
  rcases h with u|u
  · rw [eventCarry,event,startEq] at u;exact Or.inl u
  obtain ⟨v,k,b,l,h,_⟩ := releaseSize _ _ (leave a w s u)
  exact Or.inr ⟨v,k,b,l,h⟩
theorem sameSilent (m : markAt a w i j x) (l : j ≤ 8) : event a w i = .silent := by
  by_contra n
  obtain ⟨z,e,lo,hi⟩ : ∃ z : ℤ, (frame w i).atSite 0 (a.site (i+1)) z ∧ -3 ≤ z ∧ z ≤ 3 := by
    rcases nextActive n with v|⟨d,k,_,u,v⟩
    · rw [v];exact ⟨1,origin w i,by decide,by decide⟩
    have r := origin w i
    cases b : (frame w i).reverse
    · refine ⟨1+d,?_,by omega,by omega⟩
      simp only [FrameOf.atSite,orient,b,Geometry.same,Bool.false_eq_true,↓reduceIte,size,pow_zero,one_mul] at r k ⊢
      omega
    refine ⟨1-d,?_,by omega,by omega⟩
    simp only [FrameOf.atSite,orient,b,Geometry.same,↓reduceIte,size,pow_zero,one_mul] at r k ⊢
    omega
  have r := FrameOf.advanceSite (p:=unitTape a) (a:=()) (t:=i+1) e j
  rw [Nat.zero_add] at r
  have h := size_mono l
  change size j ≤ 256 at h
  exact excludeMark (r:=3) (n:=0) (by change -4*1 < z;omega) (by change z < 4*1;omega)
    r ⟨x,m.1,m.2.1,m.2.2.symm⟩ (by rw [Nat.zero_add];omega)
theorem priorSilent (m : markAt a w i j x) (l : j ≤ 8) (hs : s ≤ i) (short : i-s+j ≤ 8) :
    event a w s = .silent := by
  induction hs using Nat.decreasingInduction with
  | self => exact sameSilent m l
  | of_succ s hs ih =>
    by_contra n
    rcases nextActive n with e|e
    · have y := ih (by omega)
      unfold event emit at y
      rw [if_pos e] at y
      split at y <;> contradiction
    have q := (limits hs e (show FrameOf.marker ⟨Sibling w i,!(w.dir i)⟩ (unitTape a) (i+1) j x () from m)).2.1 (by decide)
    omega
#print axioms priorSilent
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
