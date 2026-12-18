import Alias29ColumnHiddenScalar
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
def allowance (x : ℚ) (n : ℕ) := ENNReal.ofReal (Stopped.cost x n:ℝ)
def unused (x : ℚ) := tailWeight (x-floorQ)
variable {x : ℚ} (lo : floorQ ≤ x) (hi : x ≤ 1)
theorem floor_nonneg : 0 ≤ floorQ := by decide +kernel
include lo hi in
theorem budget_split (n : ℕ) :
    allowance x n = ENNReal.ofReal ((floorQ*n:ℚ):ℝ) + hitWeight (x-floorQ) n := by
  unfold allowance Stopped.cost hitWeight
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (mul_nonneg floor_nonneg (Nat.cast_nonneg _)))
    (Rat.cast_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ (decay x lo hi).1 (decay x lo hi).2)))]
include lo hi in
theorem covers_all (n : ℕ) : 1 ≤ allowance x n + unused x n := by
  rw [budget_split lo hi,add_assoc,unused,
    (Counter92.weights (sub_nonneg.mpr lo) (show x-floorQ ≤ 1 by linarith [floor_nonneg]) n).1]
  exact le_add_left le_rfl
include lo hi in
theorem budget_next (n : ℕ) :
    allowance x n + unused x n * ENNReal.ofReal (x:ℝ) ≤ allowance x (n+1) := by
  have p := floor_nonneg
  have u := decay x lo hi
  unfold allowance unused tailWeight
  rw [←ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (pow_nonneg u.1 n)),
      ←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (bounds lo hi n).1)
        (mul_nonneg (Rat.cast_nonneg.mpr (pow_nonneg u.1 n)) (Rat.cast_nonneg.mpr (p.trans lo)))]
  apply ENNReal.ofReal_le_ofReal
  rw [←Rat.cast_mul,←Rat.cast_add]
  have a : Stopped.cost x n + (1-(x-floorQ))^n*x ≤ Stopped.cost x (n+1) := by
    unfold Stopped.cost
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    have e : (1-(x-floorQ))^n ≤ 1 := pow_le_one₀ u.1 u.2
    linarith only [mul_nonneg p (sub_nonneg.mpr e)]
  exact (Rat.cast_le (K:=ℝ)).mpr a

include lo hi in
theorem carry_step {A : Type} (dist : ProbComp A) (p f : A → ℝ≥0∞) (n : ℕ)
    (pay : expectedValue dist p ≤ ENNReal.ofReal (x:ℝ))
    (step : ∀ t, f t ≤ allowance x n + unused x n * p t) :
    expectedValue dist f ≤ allowance x (n+1) := by
  apply (expectedValue_mono dist step).trans
  rw [expectedValue_add,ev_const,ev_const_mul]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl pay)).trans (budget_next lo hi n)
#print axioms carry_step
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
