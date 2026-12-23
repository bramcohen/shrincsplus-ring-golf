import RetryRates

/-! UNTESTED. The existing live-mass certificate gives a sharper rate gap than `rates`: since the missing mass is
54300924 out of Z = 2826625351680 (about 1.92e-5), acceptance minus the attempt rate is at most acc/49152, not
only acc/32768. (It is not below acc/65536.) -/
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
set_option exponentiation.threshold 5000

/-- UNTESTED. Rate gap at most acc/49152. -/
theorem rate_gap (a : Bad) : Alt131.acc - rate a ≤ Alt131.acc / 49152 := by
  have hb : 0 ≤ Alt131.acc := by decide +kernel
  have hz : (0:ℚ) < Z := by decide +kernel
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (liveMass a).1) hz.le) hb
  unfold rate
  exact (sub_le_sub_left h _).trans (by decide +kernel)

#print axioms rate_gap
end
end Short2755.Primary.RootGame.RetryBudget
