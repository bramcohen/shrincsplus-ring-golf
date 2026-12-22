import Uniform2754ChainOrderedProofNativeKeySet9
import Uniform2754ChainOrderedProofNativeCombinedQ9C0Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore9
import Uniform2754ChainOrderedProofNativeCombinedQ9C0B8
import Uniform2754ChainOrderedProofNativeCombinedQ9C0B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ9T41BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 4 10 0 16 Top9R0.X Top9R0.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 40 10 0 u 9 := by
  rw [S,Contract.headSheetEq columns 4 10 0 16 (by decide) Top9R0.ok Top9R0.tableOK,Contract.width 4 40 10 0 16 u 9 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine9x10 S 4
def otherBatches : List (Frame (poolCheck S)) := pool9x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 9 40 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ9T41BP
