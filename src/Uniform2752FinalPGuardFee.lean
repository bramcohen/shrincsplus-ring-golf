import Uniform2752FinalPModelTerm
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
theorem laneTheta_nonneg (q K r : ℕ) : 0 ≤ laneTheta q K r := by
 unfold laneTheta
 split_ifs
 · exact le_rfl
 · have hU : (0 : ℚ) ≤ Load.unitCap 0 := Load.capPos 0
   have hW : (0 : ℚ) ≤ Moment.width := by unfold Moment.width; norm_num
   exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hW hU) (by norm_num))
      (by positivity)) (by positivity)) (by positivity))
    (by positivity)
end
end Uniform2754.ChainDetailed.Product
