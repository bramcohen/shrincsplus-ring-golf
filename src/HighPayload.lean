import HighTerm
namespace Short2755.Primary.RootGame.HighTail
open Windows Grid.Join.CoverageSplit RateAudit FitsCert ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def excess (k : Fin 3) (H : List Choice) :=
 if H.length ≤ 28 then (0:ℚ) else
  umean Choice fun t => if RootPrice.passes (16*2^k.val) {h | h ∈ H} t then (1:ℚ) else 0
theorem positive (k : Fin 3) (H : List Choice) : 0 ≤ excess k H := by
 unfold excess
 split
 · exact le_rfl
 · apply umean_nonneg
   intro t
   split <;> norm_num
end
end Short2755.Primary.RootGame.HighTail
