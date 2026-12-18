import Alias29ContactsRepair
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
structure FrameOf where
  site : Site
  reverse : Bool
namespace FrameOf
variable (f : FrameOf)
def atSite (i : ℕ) (y : Site) (z : ℤ) :=
  Geometry.same (orient f.reverse f.site.val y.val i) z
def turnBit (c : Bool) := if f.reverse then !c else c
theorem zeroSite : f.atSite 0 f.site 0 := by
  simp [atSite,orient,size,Geometry.same]
theorem stepSite {i : ℕ} {y : Site} {z : ℤ} (a : f.atSite i y z) (c : Bool) :
    f.atSite (i+1) (step y (f.turnBit c)) (2*z+c.toNat) := by
  have b : ((step y (f.turnBit c)).val:ℤ) = child y.val (f.turnBit c).toNat := by
    simp [step,child]
  unfold atSite at *
  rw [b]
  have d := orientStep f.reverse f.site.val y.val (f.turnBit c).toNat i
  have e : (if f.reverse then 1-((f.turnBit c).toNat:ℤ) else (f.turnBit c).toNat) = c.toNat := by
    cases h : f.reverse <;> cases c <;> simp [turnBit,h]
  rw [e] at d
  exact Eq.trans d (by unfold Geometry.same child at *;omega)
theorem otherSite {i : ℕ} {x y : Site} {z : ℤ} (a : f.atSite i y z) (c b : Bool)
    (ne : x ≠ y) (e : step x b = step y (f.turnBit c)) :
    f.atSite i x (1024+(z+c.toNat)) := by
  have q := eqChild _ _ _ _ e
  have d : b ≠ f.turnBit c := by
    rintro rfl
    have u := childInjective q
    apply ne
    apply Fin.ext
    unfold Geometry.same at u
    omega
  have h : 1-((f.turnBit c).toNat:ℤ) = b.toNat := by
    cases r : f.turnBit c <;> cases b <;> simp_all
  have s := (otherParent (bitNat (f.turnBit c))).mp (by rw [h];exact q :
    child x.val (1-((f.turnBit c).toNat:ℤ)) = child y.val (f.turnBit c).toNat)
  cases r : f.reverse <;> cases c <;>
    simp only [atSite,orient,turnBit,r,if_true,if_false,Bool.false_eq_true,Bool.not_true,
      Bool.not_false,Bool.toNat_true,Bool.toNat_false,Geometry.same] at a s ⊢ <;> omega

def covers (k : ℕ) (x : ℤ) (i : ℕ) (z : ℤ) :=
  (2*x-1)*size (i-k-1) ≤ z ∧ z < (2*x+1)*size (i-k-1)
theorem extendCover {k i : ℕ} {x z : ℤ} (l : k < i) (h : covers k x i z) (c : Bool) :
    covers k x (i+1) (2*z+c.toNat) := by
  unfold covers at *
  rw [show i+1-k-1=i-k-1+1 by omega,size_succ,mul_left_comm (2*x-1) 2,mul_left_comm (2*x+1) 2]
  have := bitNat c
  unfold bit at *
  omega
theorem newCover (i : ℕ) (z : ℤ) (c : Bool) :
    covers i (z+c.toNat) (i+1) (2*z+c.toNat) := by
  cases c <;> simp [covers,size] <;> omega
#print axioms stepSite
#print axioms otherSite
end FrameOf
end
end Short2755.Primary.RootGame.Alias29.Contacts
