import Uniform2754ChainOrderedProofNativeKeySet17
import Uniform2754ChainOrderedProofNativeCombinedQ17C0B9Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore17
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ17T37BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 4 9 0 16 Top17R0.X Top17R0.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 36 9 0 u 17 := by
  rw [S,Contract.headSheetEq columns 4 9 0 16 (by decide) Top17R0.ok Top17R0.tableOK,Contract.width 4 36 9 0 16 u 17 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine17x9 S 4
def otherBatches : List (Frame (poolCheck S)) := pool17x9 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 17 36 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ17T37BP
