import Uniform2754SmallPinExclude
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Path} {t c h : ℕ} {z : ℤ}

theorem priorNine (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+z)) (sz : 0 ≤ z) (lt : z ≤ size c)
    (hc : h < c) (nine : c = 9) (b d : Bool)
    (eq : step (a.site (t+h)) b = step (p.site (t+h)) d) :
    z < size (8-h) ∧ f.atSite h (p.site (t+h)) (2*size h-1) ∧
    f.turnBit (a.dir (t+h))=true ∧ f.turnBit b=false := by
  obtain ⟨y,s,m,n⟩ := branch (t:=t) (c:=0) start (Nat.zero_le h)
  simp only [Nat.sub_zero,mul_one] at m n
  obtain ⟨i,il,iu,w⟩ := childAt s d
  rw [←eq] at w
  let v := 2*y+i+((f.turnBit (a.dir (t+h))).toNat:ℤ)-(f.turnBit b).toNat
  have r : f.atSite (h+1) (a.site (t+(h+1))) v := by
    rw [←Nat.add_assoc,a.follows]
    unfold FrameOf.atSite Geometry.same orient at w ⊢
    unfold v FrameOf.turnBit
    simp only [step] at w ⊢
    cases hf : f.reverse <;> cases b <;> cases ha : a.dir (t+h) <;> simp [hf] at w ⊢ <;> omega
  have bit (d : Bool) : d.toNat ≤ 1 := by cases d <;> decide
  have bl := bit (f.turnBit (a.dir (t+h)))
  have bu := bit (f.turnBit b)
  have pv := size_pos h
  have vl : 0 ≤ v := by unfold v;omega

  have vu : v ≤ 2*size (h+1) := by rw [size_succ];unfold v;omega
  obtain ⟨x,u,l,g⟩ := branch (t:=t) (c:=h+1) r hc
  have xl : 0 ≤ x := (mul_nonneg (by have := size_pos (c-(h+1));omega) vl).trans l
  have fac : size (c-(h+1)) * (2*size (h+1))=1024 := by
    rw [mul_left_comm,←size_add,Nat.sub_add_cancel hc,nine]
    decide
  have pow := size_mono (show c-(h+1) ≤ 8 by omega)
  change size (c-(h+1)) ≤ 256 at pow
  have np : 0 ≤ size (c-(h+1)) := by have := size_pos (c-(h+1));omega
  have ku := mul_le_mul_of_nonneg_left vu np
  rw [mul_add,mul_one] at g
  have limit : size c = 512 := by rw [nine];decide
  have same : Geometry.same x (1024+z) := u.symm.trans e
  unfold Geometry.same at same
  have xx : x=1024+z := by omega
  have tight : v=2*size (h+1) := by
    by_contra ne
    have q := mul_le_mul_of_nonneg_left (show v+1 ≤ 2*size (h+1) by omega) np
    rw [mul_add,mul_one] at q
    omega
  refine ⟨by rw [show 8-h=c-(h+1) by omega];omega,?_⟩
  unfold v at tight
  rw [size_succ] at tight
  have yy : y=2*size h-1 := by omega
  rw [yy] at s
  refine ⟨s,?_,?_⟩
  · have bb : (f.turnBit (a.dir (t+h))).toNat = 1 := by omega
    cases q : f.turnBit (a.dir (t+h)) <;> simp [q] at bb ⊢
  · have bb : (f.turnBit b).toNat=0 := by omega
    cases q : f.turnBit b <;> simp [q] at bb ⊢
#print axioms priorNine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
