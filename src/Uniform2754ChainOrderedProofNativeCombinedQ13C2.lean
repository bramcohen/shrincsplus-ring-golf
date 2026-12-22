import Uniform2754ChainOrderedProofNativeKeySet13
import Uniform2754ChainOrderedProofNativeCombinedQ13C2Columns
import Uniform2754ChainOrderedProofNativeLines13
import Uniform2754ChainOrderedProofNativeRolling
import Uniform2754ChainOrderedProofNativeCombinedQ13C2B8
import Uniform2754ChainOrderedProofNativeCombinedQ13C2B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ13T43BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.rollSheet columns 4 10 2 16 Lines13.X Lines13.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 42 10 2 u 13 := by
  rw [S,Contract.rollSheetEq columns 4 10 2 16 (by decide) Lines13.ok Lines13.tableOK,Contract.width 4 42 10 2 16 u 13 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine13x10 S 4
def otherBatches : List (Frame (poolCheck S)) := pool13x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 13 42 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ13T43BP
