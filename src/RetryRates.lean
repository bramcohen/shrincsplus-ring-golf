import RetryBudget
import RootFitsRetry
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
set_option exponentiation.threshold 5000
attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit

def rate (a : Bad) : ℚ := Alt131.acc * ((weight a : ℚ)/Z)

theorem attempt {F : Frozen} {a : Bad} {s : Offer.State} (o : Ordinary F a) (hs : clean a s)
    (u : s.rej ≤ 25) :
    umean Digest (now F s unitPay) = rate a := by
  rw [funext (nowEq o hs unitPay)]
  simp only [u,if_true,gated,unitTarget,mul_one,rate]

theorem rates (a : Bad) :
    1/120000 ≤ rate a ∧ Alt131.acc-rate a ≤ Alt131.acc*D ∧ rate a ≤ Alt131.acc := by
  have hb : 0 ≤ Alt131.acc := by decide +kernel
  have hz : (0:ℚ) < Z := by decide +kernel
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (liveMass a).1) hz.le) hb
  have j := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (liveMass a).2) hz.le) hb
  unfold rate
  refine ⟨le_trans ?_ h, (sub_le_sub_left h _).trans ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rwa [div_self hz.ne',mul_one] at j

#print axioms rates
#print axioms attempt
end
end Short2755.Primary.RootGame.RetryBudget
