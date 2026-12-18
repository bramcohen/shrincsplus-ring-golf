import Uniform2754HighSourceOrbitFirstForced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
theorem cancelSlope (i : ℕ) (x y : ℤ)
    (e : Geometry.same (size i*x) (size i*y)) : Geometry.same x y := by
  induction i with
  | zero => simpa [size] using e
  | succ i ih =>
    rw [size_succ,mul_assoc,mul_assoc] at e
    exact ih (same_of_double e)

def landing (r : Bool) (i : ℕ) (z : ℤ) (s : Site) : Site :=
  ⟨((size i*s.val + if r then size i-1-z else z)%2049).toNat,by omega⟩

theorem lands (r : Bool) (i : ℕ) (z : ℤ) (s x : Site) :
    (FrameOf.mk s r).atSite i x z ↔ x=landing r i z s := by
  rw [Fin.ext_iff]
  cases r <;> simp only [FrameOf.atSite,Geometry.same,Geometry.orient,landing,
    Bool.false_eq_true,if_false,if_true] <;> omega

theorem oneLanding (r : Bool) (i : ℕ) (z : ℤ) : Function.Injective (landing r i z) := by
  intro s t e
  have a := (lands r i z s _).mpr e.symm
  have b := (lands r i z t _).mpr rfl
  have h : Geometry.same (size i*s.val) (size i*t.val) := by
    cases r <;> simp only [FrameOf.atSite,Geometry.same,Geometry.orient,
      Bool.false_eq_true,if_false,if_true] at a b ⊢ <;> omega
  have q := cancelSlope i _ _ h
  unfold Geometry.same at q
  apply Fin.ext
  omega

#print axioms oneLanding
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
