import Uniform2754ChainPrefixProofMiddle5U16
import Uniform2754ChainPrefixProofIndexParts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Middle5U16
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000000
set_option maxRecDepth 42000
set_option exponentiation.threshold 20000000
set_option Elab.async false
def aim7 := pad (Higher.advance 16 7 5 6 (useDeck 7) cut (raisePage joint)) 12
private theorem part7x0 : rangeOK v7 aim7 0 12 = true := by decide +kernel
private theorem part7x12 : rangeOK v7 aim7 12 12 = true := by decide +kernel
private theorem part7x24 : rangeOK v7 aim7 24 12 = true := by decide +kernel
private theorem part7x36 : rangeOK v7 aim7 36 6 = true := by decide +kernel
theorem pass7 : Index.ticket 16 5 6 useDeck cut main joint 12 7 = true := by
  have full : rangeOK v7 aim7 0 42 = true := (joinParts (total:=42) (joinParts (total:=36) (joinParts (total:=24) part7x0 part7x12 rfl rfl) part7x24 rfl rfl) part7x36 rfl rfl)
  exact finishRange (u:=16) (n:=5) (N:=6) (v:=12) (j:=7) (A:=useDeck) (C:=cut)
    (F:=main) (P:=joint) (Q:=aim7) (b:=v7) (m:=42) rfl rfl rfl full
#print axioms pass7
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Middle5U16
