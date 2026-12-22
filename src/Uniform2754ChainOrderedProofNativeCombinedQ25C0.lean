import Uniform2754ChainOrderedProofNativeKeySet25
import Uniform2754ChainOrderedProofNativeCombinedQ25C0Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore25
import Uniform2754ChainOrderedProofNativeCombinedQ25C0B8
import Uniform2754ChainOrderedProofNativeCombinedQ25C0B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ25T41BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 3 10 0 16 Top25R0.X Top25R0.table
theorem checked (u : ℕ) : S = Census.selectedSheet 3 40 10 0 u 25 := by
  rw [S,Contract.headSheetEq columns 3 10 0 16 (by decide) Top25R0.ok Top25R0.tableOK,Contract.width 3 40 10 0 16 u 25 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine25x10 S 1
def otherBatches : List (Frame (poolCheck S)) := pool25x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 25 40 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ25T41BP
