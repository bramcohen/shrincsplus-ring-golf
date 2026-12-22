import Uniform2754ChainOrderedProofNativeKeySet20
import Uniform2754ChainOrderedProofNativeCombinedQ20C0Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore20
import Uniform2754ChainOrderedProofNativeCombinedQ20C0B8
import Uniform2754ChainOrderedProofNativeCombinedQ20C0B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ20T41BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 3 10 0 16 Top20R0.X Top20R0.table
theorem checked (u : ℕ) : S = Census.selectedSheet 3 40 10 0 u 20 := by
  rw [S,Contract.headSheetEq columns 3 10 0 16 (by decide) Top20R0.ok Top20R0.tableOK,Contract.width 3 40 10 0 16 u 20 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine20x10 S 2
def otherBatches : List (Frame (poolCheck S)) := pool20x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 20 40 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ20T41BP
