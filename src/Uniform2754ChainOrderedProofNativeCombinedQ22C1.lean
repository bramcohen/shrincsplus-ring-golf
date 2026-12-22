import Uniform2754ChainOrderedProofNativeKeySet22
import Uniform2754ChainOrderedProofNativeCombinedQ22C1Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore22
import Uniform2754ChainOrderedProofNativeCombinedQ22C1B8
import Uniform2754ChainOrderedProofNativeCombinedQ22C1B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ22T42BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 3 10 1 16 Top22R1.X Top22R1.table
theorem checked (u : ℕ) : S = Census.selectedSheet 3 41 10 1 u 22 := by
  rw [S,Contract.headSheetEq columns 3 10 1 16 (by decide) Top22R1.ok Top22R1.tableOK,Contract.width 3 41 10 1 16 u 22 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine22x10 S 1
def otherBatches : List (Frame (poolCheck S)) := pool22x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 22 41 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ22T42BP
