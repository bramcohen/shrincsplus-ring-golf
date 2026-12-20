import Uniform2754CarrierRawMenu

/-! A low bucket can be checked without constructing higher digits. -/
namespace Uniform2754.CarrierRawMenu

def low (B L : ℕ) : List Slot → ℕ → ℕ
  | [], _ => 1 % B^L
  | f::fs, a => ((f a).map fun w =>
      let k := code (marks w) (early w) (returned w)
      if k < L then fee w * B^k * low B L fs (a+marks w) else 0).sum % B^L

theorem low_eq (B L : ℕ) (fs : List Slot) (a : ℕ) :
    low B L fs a = packed B fs a % B^L := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih =>
    rw [low,packed]
    induction f a with
    | nil => rfl
    | cons w ws hw =>
      simp only [List.map_cons,List.sum_cons]
      rw [Nat.add_mod,hw,← Nat.add_mod _ _ (B^L)]
      by_cases h : code (marks w) (early w) (returned w) < L
      · rw [if_pos h,ih,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod]
      · have div : B^L ∣ fee w * B^code (marks w) (early w) (returned w) *
            packed B fs (a+marks w) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (pow_dvd_pow B (Nat.le_of_not_gt h)) _) _
        rw [if_neg h,Nat.add_mod,Nat.add_mod (fee w * _ * _),
          Nat.mod_eq_zero_of_dvd div,Nat.zero_mod]

theorem low_bucket (fs : List Slot) (a B : ℕ) (len : fs.length ≤ 4)
    (cap : packed 1 fs a < B) (j e l : ℕ) (hj : j < 29) (he : e < 29) :
    low B (code j e l + 1) fs a / B^code j e l = bucket (paths fs a) j e l := by
  rw [low_eq,pow_succ,Nat.mod_mul_right_div_self,read_bucket fs a B len cap j e l hj he]

#print axioms low_bucket
end Uniform2754.CarrierRawMenu
