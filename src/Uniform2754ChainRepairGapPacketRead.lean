import Uniform2754ChainRepairGapPacketCap

namespace Uniform2754.Packet
open Polynomial Finset Small.Packed Alias29.Radix
noncomputable section
set_option maxHeartbeats 2000000

theorem suffix (R n m : ℕ) (a : ℕ → ℕ) :
    encode R (n+m) a ≡ encode R n a [MOD R^n] := by
  induction m with
  | zero => exact Nat.ModEq.refl _
  | succ m ih =>
    rw [← Nat.add_assoc]
    have plus : encode R (n+m+1) a = encode R (n+m) a + a (n+m)*R^(n+m) :=
      sum_range_succ _ _
    rw [plus,pow_add, mul_comm (R^n),← mul_assoc]
    unfold Nat.ModEq at ih ⊢
    rw [Nat.add_mul_mod_self_right]
    exact ih

theorem eval_prefix (p : ℕ[X]) (R n : ℕ) :
    p.eval R ≡ encode R n p.coeff [MOD R^n] := by
  rw [eval_eq_sum_range' (show p.natDegree < n+(p.natDegree+1) by omega)]
  exact suffix R n (p.natDegree+1) p.coeff

theorem limb_same {x y R i n : ℕ} (e : x ≡ y [MOD R^n]) (hi : i < n) :
    limb R x i = limb R y i := by
  have eq := e.of_dvd (pow_dvd_pow R (show i+1 ≤ n from hi))
  rw [pow_succ] at eq
  unfold limb
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,eq]

theorem Safe.read {S M c D R z : ℕ} {p : ℕ[X]} (a : Safe S M c p)
    (fits : c*(1+(D+1)*S*M)^D < R) (e : z ≡ p.eval R [MOD R^((D+1)*S)])
    {i : ℕ} (hi : i < (D+1)*S) : limb R z i = p.coeff i := by
  have hr : 0 < R := lt_of_le_of_lt (Nat.zero_le _) fits
  rw [limb_same (e.trans (eval_prefix _ _ _)) hi,limb,← field]
  exact extract R hr _ p.coeff (fun _ h => a.bound fits h) i hi

#print axioms Safe.read
end
end Uniform2754.Packet
