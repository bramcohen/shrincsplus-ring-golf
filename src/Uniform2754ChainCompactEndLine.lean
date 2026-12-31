import Uniform2754ChainCompactEndUnits
namespace Uniform2754.ChainCompact.End
open Finset Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group Paired.ChainHistory
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 100000
theorem line_sum (m w n : ℕ) (f g : ℕ → ℚ) :
  ∑ i ∈ range n, blend m w (f i) (g i) =
  blend m w (∑ i ∈ range n, f i) (∑ i ∈ range n, g i) := by
 simpa using (blend_sum (m:=m) (w:=w) (range n) (fun _ => 1) f g)
theorem contract_line (m w n : ℕ) (M : ChainActive.Matrix)
  (f g : ℕ → ℕ → ℕ → ℚ) :
  ChainActive.contract n M (fun a c j => blend m w (f a c j) (g a c j)) =
  blend m w (ChainActive.contract n M f) (ChainActive.contract n M g) := by
 unfold ChainActive.contract
 simp_rw [blend_sum,line_sum]
end Uniform2754.ChainCompact.End
