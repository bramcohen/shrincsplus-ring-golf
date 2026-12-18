import Uniform2754SmallWitness
import Uniform2754ChainBinsFastResult
import Uniform2754SmallBlob
import Uniform2754ChainCompactEndLayout
namespace Uniform2754.Small.Digits
open ChainCompact Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
set_option exponentiation.threshold 2000000
set_option maxHeartbeats 80000000
set_option maxRecDepth 45000
open Packed.Dense
def chunk (x : ℕ) : ℤ := isum (fun y => isum (fun z => isum (sparseFused 16 2 1 0 0 0 x y z) 10) 10) 10
theorem chunk0 : chunk 0 = (eval% Generator.hint 16 2 1 0 0 0 0 0 10) := by decide +kernel
theorem chunk1 : chunk 1 = (eval% Generator.hint 16 2 1 0 0 0 1 0 10) := by decide +kernel
theorem chunk2 : chunk 2 = (eval% Generator.hint 16 2 1 0 0 0 2 0 10) := by decide +kernel
theorem chunk3 : chunk 3 = (eval% Generator.hint 16 2 1 0 0 0 3 0 10) := by decide +kernel
theorem chunk4 : chunk 4 = (eval% Generator.hint 16 2 1 0 0 0 4 0 10) := by decide +kernel
theorem chunk5 : chunk 5 = (eval% Generator.hint 16 2 1 0 0 0 5 0 10) := by decide +kernel
theorem chunk6 : chunk 6 = (eval% Generator.hint 16 2 1 0 0 0 6 0 10) := by decide +kernel
theorem chunk7 : chunk 7 = (eval% Generator.hint 16 2 1 0 0 0 7 0 10) := by decide +kernel
theorem chunk8 : chunk 8 = (eval% Generator.hint 16 2 1 0 0 0 8 0 10) := by decide +kernel
theorem chunk9 : chunk 9 = (eval% Generator.hint 16 2 1 0 0 0 9 0 10) := by decide +kernel
theorem firstFull : confirms 16 2 1 0 0 0
    (End.expand 1 ⟨0xa0a0a0704040404040404040400, 0x15572800000000000000000000004f6ac8600d3800000000⟩) = true := by
  unfold confirms
  rw [sparseFusedEq _ _ _ _ _ _ (Or.inl rfl)]
  change decide (isum chunk 10 = _) = true
  simp only [isum,chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9]
  decide +kernel
#print axioms firstFull
end Uniform2754.Small.Digits
