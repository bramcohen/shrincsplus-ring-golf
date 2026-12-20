import Uniform2754IncompletePrefixPinned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem

theorem wrapCap (x n y : ℕ) : wraps x n y * 2^(min 11 n) ≤ 2^n := by
  have e : (2:ℕ)^(n-min 11 n) * 2^(min 11 n) = 2^n := by
    rw [←pow_add,Nat.sub_add_cancel (min_le_right _ _)]
  have small : (2:ℕ)^(min 11 n) < 2049 := by
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)) (by decide)
  have lim : (2:ℕ)^n < 2^(n-min 11 n) * 2049 :=
    e.symm.trans_lt (Nat.mul_lt_mul_of_pos_left small (by positivity))
  have cap : wraps x n y ≤ 2^(n-min 11 n) := by
    unfold wraps
    split <;> omega
  exact (Nat.mul_le_mul_right _ cap).trans e.le

theorem wrapRate (x n y : ℕ) :
    (wraps x n y : ℚ) / 2^n ≤ 1 / (2:ℚ)^(min 11 n) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast wrapCap x n y

#print axioms wrapRate
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
