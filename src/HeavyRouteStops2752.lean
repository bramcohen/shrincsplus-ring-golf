import HeavyRouteWeights2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

open Packed Fourth.Batch40
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
variable {p : Fin 44} {d : ℕ}

def offNum (p : Fin 44) (i : ℕ) : ℕ :=
  2^(40-(p.val+1)) - (if i = 0 then 1 else 0)

def offA (p : Fin 44) (d : ℕ) : ℚ :=
  if p.val+1 = 40 then 0 else
    atDegree (span p.val) d (offNum p) / 2^(40-(p.val+1))

def carried (p : Fin 44) (d stop : ℕ) : ℚ :=
  atDegree (span p.val) d expFee / 2^(stop-(p.val+1))

theorem offA_le (hp : 36 ≤ p.val) (lo : 0 < d) (hi : d ≤ 45) :
    off40 p d ≤ offA p d := by
  by_cases last : p.val+1 = 40
  · simp [off40,offFee,last,offA]
  have ok : fits (span p.val) (offNum p) := by
    refine ⟨height hp,fun i _ => (Nat.sub_le _ _).trans ?_⟩
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 40-(p.val+1) ≤ 9 by omega)
  rw [offA,if_neg last]
  refine weighted_le ok lo hi _ (by positivity) (offFee p) ?_
  intro i
  by_cases a : i = 0
  · rw [offFee,if_neg last,if_pos a,offNum,if_pos a,
      Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,sub_div,div_self (by positivity)]
  · simp [offFee,last,a,offNum,div_self (by positivity : (2:ℚ)^(40-(p.val+1)) ≠ 0)]

theorem carried_le (hp : 36 ≤ p.val) (stop : p.val < 40) (lo : 0 < d) (hi : d ≤ 45) :
    carry40 p d ≤ carried p d 40 := by
  refine weighted_le (exp_ok (height hp)) lo hi ((2:ℚ)^(40-(p.val+1))) (by positivity) (carryPrice p) ?_
  intro i
  rw [carryEq p i stop,expFee,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]

theorem offB_le (hp : 36 ≤ p.val) (lo : 0 < d) (hi : d ≤ 45) :
    off44 p d ≤ sizeFactor d * atDegree (span p.val) d (fun _ => 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (constant_le (height hp) lo hi)
    (by unfold sizeFactor; split <;> norm_num))
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun g hg => le_of_eq (congrArg sizeFactor (last_length lo hg))

theorem carryB_le (hp : 36 ≤ p.val) (lo : 0 < d) (hi : d ≤ 45) :
    carry44 p d ≤ sizeFactor d * carried p d 44 := by
  have a := weighted_le (exp_ok (height hp)) lo hi ((2:ℚ)^(44-(p.val+1))) (by positivity) (endRate p) (end_eq p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by unfold sizeFactor; split <;> norm_num))
  rw [mul_sum]
  unfold carry44
  apply sum_le_sum
  intro g hg
  rw [last_length lo hg]

#print axioms offA_le
#print axioms carried_le
#print axioms offB_le
#print axioms carryB_le
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
