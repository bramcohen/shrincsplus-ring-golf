import Uniform2754ChainRepairGapOriginLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}


def bits (x y z w : Bool) : Masks.Mask :=
  fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else w

def bitEquiv : Masks.Mask ≃ Bool × Bool × Bool × Bool where
  toFun a := (a 0,a 1,a 2,a 3)
  invFun a := bits a.1 a.2.1 a.2.2.1 a.2.2.2
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv a := by rfl

theorem maskSum (f : Masks.Mask → ℤ) :
    ∑ z : Masks.Mask, f z =
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, ∑ w : Bool, f (bits x y z w) := by
  rw [← Equiv.sum_comp bitEquiv.symm f]
  simp only [Fintype.sum_prod_type]
  rfl

def diff2 (f : Bool → Bool → ℤ) :=
  (f true true + -f true false) + (-f false true + f false false)

def diff3 (f : Bool → Bool → Bool → ℤ) :=
  - diff2 (f true) + diff2 (f false)

theorem signsTwo (f : Masks.Mask → ℤ) :
    ∑ z : Masks.Mask, orientInt (fixedMask 2 ∅) z * f z =
    diff2 (fun x y => f (bits x y true true)) := by
  rw [maskSum]
  simp [orientInt, Fin.prod_univ_succ, fixedMask, bits, diff2]

theorem signsThree (f : Masks.Mask → ℤ) :
    ∑ z : Masks.Mask, orientInt (fixedMask 3 ∅) z * f z =
    diff3 (fun x y z => f (bits x y z true)) := by
  rw [maskSum]
  simp [orientInt, Fin.prod_univ_succ, fixedMask, bits, diff3, diff2]
  ring

#print axioms signsThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
