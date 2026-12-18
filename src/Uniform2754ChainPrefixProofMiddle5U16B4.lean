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
def aim4 := pad (Higher.advance 16 4 5 6 (useDeck 4) cut (raisePage (loadStep main 5))) 12
private theorem part4x0 : rangeOK v4 aim4 0 42 = true := by decide +kernel
private theorem part4x42 : rangeOK v4 aim4 42 42 = true := by decide +kernel
private theorem part4x84 : rangeOK v4 aim4 84 42 = true := by decide +kernel
private theorem part4x126 : rangeOK v4 aim4 126 42 = true := by decide +kernel
private theorem part4x168 : rangeOK v4 aim4 168 42 = true := by decide +kernel
private theorem part4x210 : rangeOK v4 aim4 210 42 = true := by decide +kernel
private theorem part4x252 : rangeOK v4 aim4 252 42 = true := by decide +kernel
private theorem part4x294 : rangeOK v4 aim4 294 42 = true := by decide +kernel
private theorem part4x336 : rangeOK v4 aim4 336 42 = true := by decide +kernel
private theorem part4x378 : rangeOK v4 aim4 378 33 = true := by decide +kernel
theorem pass4 : Index.ticket 16 5 6 useDeck cut main (loadStep main 5) 12 4 = true := by
  have full : rangeOK v4 aim4 0 411 = true := (joinParts (total:=411) (joinParts (total:=378) (joinParts (total:=336) (joinParts (total:=294) (joinParts (total:=252) (joinParts (total:=210) (joinParts (total:=168) (joinParts (total:=126) (joinParts (total:=84) part4x0 part4x42 rfl rfl) part4x84 rfl rfl) part4x126 rfl rfl) part4x168 rfl rfl) part4x210 rfl rfl) part4x252 rfl rfl) part4x294 rfl rfl) part4x336 rfl rfl) part4x378 rfl rfl)
  exact finishRange (u:=16) (n:=5) (N:=6) (v:=12) (j:=4) (A:=useDeck) (C:=cut)
    (F:=main) (P:=(loadStep main 5)) (Q:=aim4) (b:=v4) (m:=411) rfl rfl rfl full
#print axioms pass4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Middle5U16
