import Uniform2754ChainOrderedProofNativeKeySet14
import Uniform2754ChainOrderedProofNativeCombinedQ14C2B9Columns
import Uniform2754ChainOrderedProofNativeLines14
import Uniform2754ChainOrderedProofNativeRolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ14T39BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.rollSheet columns 4 9 2 16 Lines14.X Lines14.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 38 9 2 u 14 := by
  rw [S,Contract.rollSheetEq columns 4 9 2 16 (by decide) Lines14.ok Lines14.tableOK,Contract.width 4 38 9 2 16 u 14 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine14x9 S 4
def otherBatches : List (Frame (poolCheck S)) := pool14x9 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 14 38 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ14T39BP
