import Uniform2754SmallPinExclude
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Path} {t c h : ℕ} {z : ℤ}

theorem priorAny (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+z)) (sz : 0 ≤ z) (lt : z ≤ size c)
    (hc : h < c) (small : c ≤ 8) (b d : Bool) :
    step (a.site (t+h)) b ≠ step (p.site (t+h)) d := by
  intro eq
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
    cases hf : f.reverse <;> cases b <;> cases ha : a.dir (t+h) <;> simp [hf,ha] at w ⊢ <;> omega
  have bit (d : Bool) : d.toNat ≤ 1 := by cases d <;> decide
  have bl := bit (f.turnBit (a.dir (t+h)))
  have bu := bit (f.turnBit b)
  have pv := size_pos h
  have vl : 0 ≤ v := by unfold v;omega
  have vu : v+1 ≤ 3*size (h+1) := by rw [size_succ];unfold v;omega
  obtain ⟨x,u,l,g⟩ := branch (t:=t) (c:=h+1) r hc
  have xl : 0 ≤ x := (mul_nonneg (by have := size_pos (c-(h+1));omega) vl).trans l
  have xu : x < 3*size c := by
    have q := mul_le_mul_of_nonneg_left vu (show 0 ≤ size (c-(h+1)) by have := size_pos (c-(h+1));omega)
    rw [mul_left_comm,←size_add,Nat.sub_add_cancel hc] at q
    exact g.trans_le q
  have limit : size c ≤ 256 := (size_mono small).trans (by decide)
  unfold FrameOf.atSite at u e
  exact different (show x < 1024+z by omega) (by omega) (u.symm.trans e)
#print axioms priorAny
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
