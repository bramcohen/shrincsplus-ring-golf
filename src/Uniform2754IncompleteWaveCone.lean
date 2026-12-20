import Uniform2754IncompleteWaveLanding
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
variable {k : Fin 3} {i C g : ℕ} {r x : Ticket} {v : Role}

theorem slotCone (time : i+1+g=C) (land : Landing k C r x v) :
    ∃ z, size (g+v.lag) ≤ z ∧ z ≤ 2*size (g+v.lag) ∧
    (Partial.frame (Event.path k r) i).atSite (g+v.lag)
      ((Event.path k x).site (i+1+(g+v.lag))) (1024+z) := by
  subst C
  obtain ⟨tr,_,y,l,h,e⟩ := land
  obtain ⟨q,lo,hi,a⟩ := Partial.positionCone (Event.path k r) i g
  let f := Partial.frame (Event.path k r) i
  have hit : Geometry.same (((Event.path k x).site (i+1+g+v.lag)).val -
      size v.lag * ((Event.path k r).site (i+1+g)).val) (1024+y) := Eq.trans tr.2.1 e
  have scaled : Geometry.same
      (size v.lag * Geometry.orient f.reverse f.site.val
        ((Event.path k r).site (i+1+g)).val g) (size v.lag * q) := by
    unfold Geometry.same
    rw [Int.mul_emod,show Geometry.orient f.reverse f.site.val
      ((Event.path k r).site (i+1+g)).val g % 2049 = q % 2049 from a,←Int.mul_emod]
  have pos : 0 ≤ size v.lag := by have := size_pos v.lag; omega
  have low := Int.mul_le_mul_of_nonneg_left lo pos
  have top := Int.mul_le_mul_of_nonneg_left (show q+1 ≤ 2*size g by omega) pos
  rw [mul_add,mul_one,mul_left_comm] at top
  refine ⟨Terminal.offset f.reverse v.lag q y,?_,?_,?_⟩
  · rw [size_add,mul_comm]
    unfold Terminal.offset
    rw [mul_add,mul_one]
    split <;> omega
  · rw [size_add,mul_comm (size g)]
    unfold Terminal.offset
    rw [mul_add,mul_one]
    split <;> omega
  rw [←Nat.add_assoc (i+1) g v.lag]
  change f.atSite _ _ _
  cases u : f.reverse <;>
    simp only [FrameOf.atSite,Geometry.same,Geometry.orient,Terminal.offset,u,
      Bool.false_eq_true,if_false,if_true,size_add,mul_add,mul_sub,mul_one] at hit scaled ⊢ <;>
    rw [mul_comm (size g) (size v.lag),mul_assoc] <;> omega

#print axioms slotCone
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
