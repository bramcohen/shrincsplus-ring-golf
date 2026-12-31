import Uniform2754OutsideTripleExceptionChain
import Uniform2754OutsideTripleRepairAlias
import Uniform2754OrdinaryHistoryWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
open Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {c d : ℕ} {x w : ℤ}
private theorem scale_add (c m : ℕ) : 2*size m*size c = size (c+(m+1)) := by
  rw [size_add,size_succ,mul_comm (size c)]

private theorem early {m : ℕ} (hi : c+(m+1) ≤ 8)
    (l : 0 ≤ x) (u : x ≤ size c) (hit : reaches (1024+x) (m+1) w)
    {y : ℤ} (yl : size (c+(m+1)) ≤ y) (yu : y ≤ 2*size (c+(m+1)))
    (eq : Geometry.same w (1024+y)) : False := by
  obtain ⟨z,a,b,h⟩ := Geometry.lift hit
  have r := size_mono hi
  change size (c+(m+1)) ≤ 256 at r
  have s := size_mono (show m ≤ c+(m+1) by omega)
  have nn := size_pos m
  have p := mul_le_mul_of_nonneg_left u (show 0 ≤ 2*size m by omega)
  rw [scale_add] at p
  have q := mul_nonneg (show 0 ≤ 2*size m by omega) l
  have e : Geometry.same z (1024+y) := Eq.trans h eq
  unfold Geometry.same at e
  omega

private theorem late {m : ℕ} (ld : 1 ≤ d) (hi : d+(m+1) ≤ 9)
    (l : 0 ≤ x) (u : x ≤ size (d+(m+1))) {y : ℤ}
    (yl : size d ≤ y) (yu : y ≤ 2*size d)
    (hit : reaches (1024+y) (m+1) w)
    (eq : Geometry.same w (1024+x)) :
    d+(m+1)=9 ∧ y = 2*size d ∧ x < size m := by
  obtain ⟨z,a,b,h⟩ := Geometry.lift hit
  have r := size_mono hi
  change size (d+(m+1)) ≤ 512 at r
  have s := size_mono (show m ≤ 7 by omega)
  change size m ≤ 128 at s
  have nn := size_pos m
  have sm := size_mono (show m+1 ≤ d+(m+1) by omega)
  rw [size_succ] at sm
  have p := mul_le_mul_of_nonneg_left yu (show 0 ≤ 2*size m by omega)
  rw [mul_left_comm (2*size m) 2,scale_add] at p
  have q := mul_le_mul_of_nonneg_left yl (show 0 ≤ 2*size m by omega)
  rw [scale_add] at q
  have e : Geometry.same z (1024+x) := Eq.trans h eq
  unfold Geometry.same at e
  have nine : d+(m+1)=9 := by
    by_contra ne
    have f := size_mono (show d+(m+1) ≤ 8 by omega)
    change size (d+(m+1)) ≤ 256 at f
    omega
  refine ⟨nine,?_,by omega⟩
  by_contra ne
  have f := mul_le_mul_of_nonneg_left (show y ≤ 2*size d - 1 by omega)
    (show 0 ≤ 2*size m by omega)
  rw [mul_sub,mul_one,mul_left_comm (2*size m) 2,scale_add] at f
  omega

variable {f : FrameOf} {H : Type} {p : Tapes H} {i : H} {s : ℕ}
theorem collides (ld : 1 ≤ d) (hd : d ≤ 8) (hc : c ≤ 9)
    (mark : f.marker p s c x i)
    {y : ℤ} (yl : size d ≤ y) (yu : y ≤ 2*size d)
    (offer : f.atSite d (p.pos i (s+d)) (1024+y)) :
    (c=d ∧ x=size d ∧ y=size d) ∨
      (c=9 ∧ y=2*size d ∧ x < size (8-d)) := by
  rcases lt_trichotomy c d with le|eq|gt
  · obtain ⟨m,rfl⟩ : ∃ m,d=c+(m+1) := ⟨d-c-1, by omega⟩
    exact False.elim (early hd mark.1 mark.2.1 (FrameOf.advanceSite mark.2.2 (m+1)) yl yu offer)
  · subst c
    have e : Geometry.same (1024+x) (1024+y) := Eq.trans (Eq.symm mark.2.2) offer
    have a := mark.1
    have b := mark.2.1
    have u := size_mono hd
    change size d ≤ 256 at u
    unfold Geometry.same at e
    left
    exact ⟨rfl,by omega,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m,c=d+(m+1) := ⟨c-d-1, by omega⟩
  have z := late ld hc mark.1 mark.2.1 yl yu (FrameOf.advanceSite offer (m+1)) mark.2.2
  rw [show 8-d=m by have := z.1; omega]
  exact Or.inr z

#print axioms collides
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
