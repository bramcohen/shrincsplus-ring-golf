import Uniform2754ChainOrderedProofNativeKeySet15
import Uniform2754ChainOrderedProofNativeCombinedQ15C1Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore15
import Uniform2754ChainOrderedProofNativeCombinedQ15C1B8
import Uniform2754ChainOrderedProofNativeCombinedQ15C1B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ15T42BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 4 10 1 16 Top15R1.X Top15R1.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 41 10 1 u 15 := by
  rw [S,Contract.headSheetEq columns 4 10 1 16 (by decide) Top15R1.ok Top15R1.tableOK,Contract.width 4 41 10 1 16 u 15 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine15x10 S 4
def otherBatches : List (Frame (poolCheck S)) := pool15x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 15 41 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ15T42BP
