import PaidRetry2752
import SignAverageMoment

/-! See docs/reduction/LogCapMoment2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.SignRetry.PaidLoop (room value2752)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 10000

theorem continuation_room : (20324 : ℝ) ≤ value2752 := by
  have hx : 0 ≤ value2752 := pow_nonneg (zero_le_one.trans (blockRate_one _)) _
  have h : (20324 : ℝ)^45 ≤ value2752^45 := by
    calc
      _ ≤ (2 : ℝ)^644 := by norm_num
      _ = (2 : ℝ)^(644 : ℝ) := by norm_num
      _ ≤ value2752^45 := by
        rw [value2752, blockRate, ← Real.rpow_mul_natCast (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        norm_num [room, BUDGET_KEYGEN, BUDGET_SIGN]
  exact le_of_not_gt fun bad => (not_lt_of_ge h) (pow_lt_pow_left₀ bad hx (by decide))

variable {A : Type} {s : Submission} {b : Keygen.Budget} {d : Keygen.Plan A}
    {sk : SecretKey} {D : Finset Query}

private theorem at_ratio (n : ℕ) :
    (blockRate BUDGET_KEYGEN ^ n) ^ ((BUDGET_KEYGEN : ℝ) / BUDGET_SIGN) =
      blockRate BUDGET_SIGN ^ n := by
  rw [blockRate,blockRate,← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul (by norm_num)]
  congr 1
  unfold BUDGET_KEYGEN BUDGET_SIGN
  push_cast
  ring

theorem lower_rate {X : Type} [Fintype X] [Nonempty X] (cost : X → ℕ)
    (price : (𝔼 x, blockRate BUDGET_KEYGEN ^ cost x) ≤ blockRate BUDGET_KEYGEN ^ 395260) :
    (𝔼 x, blockRate BUDGET_SIGN ^ cost x) ≤ blockRate BUDGET_SIGN ^ 395260 := by
  let t := (BUDGET_KEYGEN : ℝ) / BUDGET_SIGN
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : 0 ≤ 1-t := by norm_num [t, BUDGET_KEYGEN, BUDGET_SIGN]
  have pos (b n : ℕ) : 0 < blockRate b ^ n :=
    pow_pos (lt_of_lt_of_le zero_lt_one (blockRate_one _)) _
  apply (div_le_one (pos _ _)).mp
  rw [Finset.expect_div]
  calc
    _ ≤ 𝔼 x, (t * (blockRate BUDGET_KEYGEN ^ cost x /
        blockRate BUDGET_KEYGEN ^ 395260) + (1-t) * 1) := by
      apply Finset.expect_le_expect
      intro x _
      rw [← at_ratio, ← at_ratio 395260,
        ← Real.div_rpow (pos _ _).le (pos _ _).le]
      have step := Real.geom_mean_le_arith_mean2_weighted ht hu
        (div_nonneg (pos BUDGET_KEYGEN (cost x)).le (pos BUDGET_KEYGEN 395260).le)
        (show (0 : ℝ) ≤ 1 by norm_num) (by ring)
      rw [Real.one_rpow, mul_one] at step
      exact step
    _ ≤ 1 := by
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
        ← Finset.expect_div]
      linarith only [mul_le_mul_of_nonneg_left ((div_le_one (pos _ _)).mpr price) ht]

theorem tree_rate (path : Keygen.Local s b d sk) (fit : b.bound < CYCLE_LIMIT)
    (cover : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (key : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER) :
    (𝔼 g : D → BitVec 256,
      blockRate BUDGET_SIGN ^ compBlocks (extend D ∅ g) (d.tree sk)) ≤
      blockRate BUDGET_SIGN ^ 395260 :=
  lower_rate _ ((path.budget_iff fit D cover).mp key)

#print axioms continuation_room
#print axioms lower_rate
#print axioms tree_rate
end
end Alias29.U2752.LogCap
