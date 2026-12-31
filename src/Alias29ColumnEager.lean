import Alias29ColumnExchange
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
set_option exponentiation.threshold 10000
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest ShrincsGolf
variable (ideal : Algorithms) (player : Player) (Q : ℕ)
theorem tableMean (D : Finset Query) (f : (D → Ans) → ℚ) (hf : ∀ x, 0 ≤ f x) :
  expectedValue (tableDraw D) (fun x => ENNReal.ofReal (f x : ℝ)) =
   ENNReal.ofReal (umean (D → Ans) f : ℝ) := by
 have hp : 0 < (Fintype.card (D → Ans) : ℝ) := by exact_mod_cast Fintype.card_pos
 rw [expectedValue_def,tsum_fintype,umean,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,
  ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_sum_of_nonneg
     (fun x _ => Rat.cast_nonneg.mpr (hf x)), ENNReal.ofReal_natCast]
 simp only [tableDraw,@probOutput_uniformSample _ (tableSampler D),
  div_eq_mul_inv,mul_comm]
 rw [←sum_mul,mul_comm]
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
