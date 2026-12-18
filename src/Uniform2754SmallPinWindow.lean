import Uniform2754OutsideTripleOwnerReview
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 27000
set_option Elab.async false
variable {f : FrameOf} {p a : Path} {t c h : ℕ} {z : ℤ}

/-- A single orientation serves both children. -/
theorem childAt {s : Site} (e : f.atSite h s z) (b : Bool) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ f.atSite (h+1) (step s b) (2*z+i) := by
  have bit : f.turnBit (f.turnBit b) = b := by
    cases v : f.reverse <;> simp [FrameOf.turnBit,v]
  have r := f.stepSite e (f.turnBit b)
  rw [bit] at r
  refine ⟨(f.turnBit b).toNat,by omega,?_,r⟩
  cases f.turnBit b <;> decide

theorem branch (e : f.atSite c (p.site (t+c)) z) (ch : c ≤ h) :
    ∃ v : ℤ, f.atSite h (p.site (t+h)) v ∧
      size (h-c)*z ≤ v ∧ v < size (h-c)*(z+1) := by
  induction h,ch using Nat.le_induction with
  | base => exact ⟨z,e,by simp [size],by simp [size]⟩
  | succ m hm ih =>
    obtain ⟨v,vp,lo,hi⟩ := ih
    obtain ⟨i,l,u,w⟩ := childAt vp (p.dir (t+m))
    refine ⟨2*v+i,?_,?_⟩
    · rwa [←Nat.add_assoc,p.follows]
    rw [show m+1-c=m-c+1 by omega, size_succ]
    constructor <;> nlinarith

theorem initial (k : Fin 3) (r : Ticket) (j : ℕ) :
    (firstFrame k r j).atSite 0 ((Event.path k r).site (j+1)) 1 := by
  rw [Path.follows]
  simp only [FrameOf.atSite,firstFrame,Sibling,orient,size,pow_zero,one_mul,Geometry.same]
  cases e : (Event.path k r).dir j <;> simp [step] <;> omega

theorem ordinary (e : f.atSite 0 (p.site t) 1) (h : ℕ) (b : Bool) :
    ∃ v : ℤ, f.atSite (h+1) (step (p.site (t+h)) b) v ∧
      size (h+1) ≤ v ∧ v < 2*size (h+1) := by
  obtain ⟨z,s,l,u⟩ := branch (t:=t) (c:=0) e (Nat.zero_le h)
  obtain ⟨i,lo,hi,w⟩ := childAt s b
  refine ⟨2*z+i,w,?_⟩
  rw [size_succ]
  simp only [Nat.sub_zero,mul_one] at l u
  constructor <;> omega

theorem markerStep (e : f.atSite c (a.site (t+c)) (1024+z)) (b : Bool) :
    ∃ v : ℤ, f.atSite (c+1) (step (a.site (t+c)) b) v ∧ 2*z-1 ≤ v ∧ v ≤ 2*z := by
  obtain ⟨i,lo,hi,w⟩ := childAt e b
  refine ⟨2*z-1+i,?_,by omega,by omega⟩
  unfold FrameOf.atSite Geometry.same at *
  omega
#print axioms markerStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
