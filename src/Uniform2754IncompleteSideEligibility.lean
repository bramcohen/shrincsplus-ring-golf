import Uniform2754IncompleteSideDigitVec
namespace Uniform2754.SideEval.Wide
variable {w t n i k v z : ℕ}

theorem digitLand (w i v z : ℕ) :
    digit w i (v &&& z) = digit w i v &&& digit w i z := by
  have eq (x : ℕ) : digit w i x = (x >>> (i*w)) &&& (2^w-1) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,digit]
  rw [eq,eq,eq,Nat.shiftRight_and_distrib]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and]
  cases (2^w-1 : Nat).testBit j <;> simp

theorem keepBelow (h : Below w k v) (z : ℕ) : Below w k (v &&& z) := by
  intro d
  rw [digitLand]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (h d)

def laneMask (w t n : ℕ) (allow : ℕ → Bool) :=
  ones (t*w) n * vec w t (fun k => if allow k then 2^w-1 else 0)

theorem maskEq (hw : 0 < w) (ht : 0 < t) (allow : ℕ → Bool) :
    laneMask w t n allow = vec w (n*t) (fun i => if allow (i%t) then 2^w-1 else 0) := by
  rw [laneMask,onesEq _ _ (Nat.mul_pos ht hw),mul_comm,times,groupVec]
  apply same
  intro d _
  rw [mul_one]
  apply same
  intro j hj
  rw [mul_comm d t,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem maskKeeps (hw : 0 < w) (ht : 0 < t) (allow : ℕ → Bool)
    (hi : i < n*t) (h : allow (i%t) = true) (v : ℕ) :
    digit w i (v &&& laneMask w t n allow) = digit w i v := by
  have bound (d : ℕ) (_ : d < n*t) :
      (if allow (d%t) then 2^w-1 else 0) < 2^w := by
    have : 0 < (2:ℕ)^w := by positivity
    split <;> omega
  rw [digitLand,maskEq hw ht,digitVec bound hi,if_pos h,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

#print axioms maskKeeps
end Uniform2754.SideEval.Wide
