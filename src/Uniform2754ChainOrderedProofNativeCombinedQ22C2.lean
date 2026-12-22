import Uniform2754ChainOrderedProofNativeKeySet22
import Uniform2754ChainOrderedProofNativeCombinedQ22C2Columns
import Uniform2754ChainOrderedProofNativeLines22
import Uniform2754ChainOrderedProofNativeRolling
import Uniform2754ChainOrderedProofNativeCombinedQ22C2B8
import Uniform2754ChainOrderedProofNativeCombinedQ22C2B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ22T43BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.rollSheet columns 3 10 2 16 Lines22.X Lines22.table
theorem checked (u : ℕ) : S = Census.selectedSheet 3 42 10 2 u 22 := by
  rw [S,Contract.rollSheetEq columns 3 10 2 16 (by decide) Lines22.ok Lines22.tableOK,Contract.width 3 42 10 2 16 u 22 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine22x10 S 1
def otherBatches : List (Frame (poolCheck S)) := pool22x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 22 42 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ22T43BP
