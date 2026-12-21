import Uniform2754IncompleteD1Parcel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

theorem rootValue {w : ℕ} (hw : 0 < w) (f : State → ℚ) (s : State) :
    rowValue 0 w f s 0 1 = f (masked s {}) := by
  have pw : 1 < (2:ℕ)^w := Nat.one_lt_two_pow hw.ne'
  have d : digit w 0 1 = 1 := by simp [digit,Nat.mod_eq_of_lt pw]
  change (∑ i ∈ range 1, (digit w i 1 : ℚ) *
    f (masked s ([({} : Marks)].getD i {}))) = _
  rw [sum_range_one,d,Nat.cast_one,one_mul]
  rfl

theorem closeScale {d : ℕ} (h : d ≤ 128) (c m x : ℕ) (z : ℚ) :
    (↑(c * m * 2^(128-d) * x : ℕ) : ℚ) * z =
      (2:ℚ)^176 * c * (x * ((m : ℚ) / 2^d / unit * z)) := by
  rw [Nat.cast_mul,mul_assoc,factorShift h]
  have u : (unit : ℚ) = 2^48 := by rw [unit,Nat.cast_pow,Nat.cast_ofNat]
  have nz : (2:ℚ)^48 ≠ 0 := pow_ne_zero _ (by decide)
  rw [u,show (2:ℚ)^176 = 2^128 * 2^48 from pow_add _ 128 48]
  calc
    _ = (2:ℚ)^128 * c * ((2:ℚ)^48 * (m / (2:ℚ)^d / 2^48) * (x * z)) := by
      rw [mul_div_cancel₀ _ nz]
    _ = _ := by ac_rfl

#print axioms rootValue
#print axioms closeScale
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
