import Uniform2754ChainOrderedProofNativePaged
import Uniform2754ChainOrderedProofNativeRolling
import Uniform2754ChainOrderedProofNativePortableBank8
import Uniform2754ChainOrderedProofNativePortableQ8P43Columns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Portable.Q8P43
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 20000000
set_option Elab.async false
def S := Contract.late frozen 10 3 16 X Grade8.table
theorem checked (u : ℕ) : S = Census.readySheet 43 10 3 u 8 := by
  rw [S,Contract.lateEq frozen 10 3 16 (X:=X) (by decide) ok Grade8.tableOK,widthEq 43 10 3 16 u 8 (by decide)]
def F : List (Frame (fineCheck S)) := fourthFine8x10 S
def Gp : List (Frame (poolCheck S)) := fourthPool8x10 S
def page := Sparse.fromRows (concat F) (concat Gp)
theorem price (u : ℕ) : Sparse.Checks page (Census.readySheet 43 10 3 u 8) := by
  rw [←checked]
  exact Sparse.fromRowsOK _ _ (concatOK F) (concatOK Gp)
#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Portable.Q8P43
