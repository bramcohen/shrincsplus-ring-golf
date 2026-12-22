import Uniform2754ChainOrderedProofNativeKeySet18
import Uniform2754ChainOrderedProofNativeCombinedQ18C2B9Columns
import Uniform2754ChainOrderedProofNativeLines18
import Uniform2754ChainOrderedProofNativeRolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ18T39BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.rollSheet columns 4 9 2 16 Lines18.X Lines18.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 38 9 2 u 18 := by
  rw [S,Contract.rollSheetEq columns 4 9 2 16 (by decide) Lines18.ok Lines18.tableOK,Contract.width 4 38 9 2 16 u 18 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine18x9 S 4
def otherBatches : List (Frame (poolCheck S)) := pool18x9 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 18 38 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ18T39BP
