import Alias29PinSilent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {a w : Path} {i j r b : ℕ} {x : ℤ}

theorem at_release (m : markAt a w i j x) (e : Released a w (i+1) b) :
    1024 < ((b:ℤ)+2) * size j := by
  obtain ⟨d,k,_,u,v⟩ := e
  obtain ⟨z,q,lo,hi⟩ : ∃ z : ℤ, (frame w i).atSite 0 (a.site (i+1)) z ∧
      -((b:ℤ)+1) ≤ z ∧ z ≤ (b:ℤ)+1 := by
    have r := origin w i
    cases h : (frame w i).reverse
    · refine ⟨1+d,?_,by omega,by omega⟩
      simp only [FrameOf.atSite,orient,h,Geometry.same,Bool.false_eq_true,↓reduceIte,
        size,pow_zero,one_mul] at r k ⊢
      omega
    refine ⟨1-d,?_,by omega,by omega⟩
    simp only [FrameOf.atSite,orient,h,Geometry.same,↓reduceIte,size,pow_zero,one_mul] at r k ⊢
    omega
  have t := FrameOf.advanceSite (p:=unitTape a) (a:=()) (t:=i+1) q j
  rw [Nat.zero_add] at t
  by_contra! bad
  exact excludeMark (r:=(b:ℤ)+1) (n:=0)
    (by rw [show size 0=1 by rfl,mul_one];omega)
    (by rw [show size 0=1 by rfl,mul_one];omega)
    t ⟨x,m.1,m.2.1,m.2.2.symm⟩
    (by rw [Nat.zero_add,add_assoc];exact bad)

def tag (b : ℕ) := min (b-1) 2

theorem age (m : markAt a w i j x) (hj : j ≤ 8)
    (e : Released a w r b) (hr : r ≤ i+1) (hb : b ≤ 4) :
    10 ≤ i+1-r+j+tag b := by
  unfold tag
  by_cases h : r ≤ i
  · obtain ⟨p,q,u⟩ := limits h e
      (show FrameOf.marker ⟨Sibling w i,!(w.dir i)⟩ (unitTape a) (i+1) j x () from m)
    omega
  have he : r = i+1 := by omega
  subst r
  have t := at_release m e
  have s : size j ≤ 256 := size_mono hj
  have big : 3 ≤ b := by
    by_contra! l
    exact (not_lt_of_ge ((Int.mul_le_mul_of_nonneg_right
      (show (b:ℤ)+2 ≤ 4 by omega) (show 0 ≤ size j by have := size_pos j;omega)).trans
      (by omega))) t
  by_contra! bad
  have z : size j ≤ 128 := size_mono (show j ≤ 7 by omega)
  exact (not_lt_of_ge ((Int.mul_le_mul_of_nonneg_right
    (show (b:ℤ)+2 ≤ 6 by omega) (show 0 ≤ size j by have := size_pos j;omega)).trans
    (by omega))) t

#print axioms age
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
