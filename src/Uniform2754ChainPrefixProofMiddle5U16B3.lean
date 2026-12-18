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
def aim3 := pad (Higher.advance 16 3 5 6 (useDeck 3) cut (raisePage (loadStep main 4))) 12
private theorem part3x0 : rangeOK v3 aim3 0 42 = true := by decide +kernel
private theorem part3x42 : rangeOK v3 aim3 42 42 = true := by decide +kernel
private theorem part3x84 : rangeOK v3 aim3 84 42 = true := by decide +kernel
private theorem part3x126 : rangeOK v3 aim3 126 42 = true := by decide +kernel
private theorem part3x168 : rangeOK v3 aim3 168 42 = true := by decide +kernel
private theorem part3x210 : rangeOK v3 aim3 210 42 = true := by decide +kernel
private theorem part3x252 : rangeOK v3 aim3 252 42 = true := by decide +kernel
private theorem part3x294 : rangeOK v3 aim3 294 42 = true := by decide +kernel
private theorem part3x336 : rangeOK v3 aim3 336 42 = true := by decide +kernel
private theorem part3x378 : rangeOK v3 aim3 378 42 = true := by decide +kernel
private theorem part3x420 : rangeOK v3 aim3 420 42 = true := by decide +kernel
private theorem part3x462 : rangeOK v3 aim3 462 42 = true := by decide +kernel
private theorem part3x504 : rangeOK v3 aim3 504 41 = true := by decide +kernel
theorem pass3 : Index.ticket 16 5 6 useDeck cut main (loadStep main 4) 12 3 = true := by
  have full : rangeOK v3 aim3 0 545 = true := (joinParts (total:=545) (joinParts (total:=504) (joinParts (total:=462) (joinParts (total:=420) (joinParts (total:=378) (joinParts (total:=336) (joinParts (total:=294) (joinParts (total:=252) (joinParts (total:=210) (joinParts (total:=168) (joinParts (total:=126) (joinParts (total:=84) part3x0 part3x42 rfl rfl) part3x84 rfl rfl) part3x126 rfl rfl) part3x168 rfl rfl) part3x210 rfl rfl) part3x252 rfl rfl) part3x294 rfl rfl) part3x336 rfl rfl) part3x378 rfl rfl) part3x420 rfl rfl) part3x462 rfl rfl) part3x504 rfl rfl)
  exact finishRange (u:=16) (n:=5) (N:=6) (v:=12) (j:=3) (A:=useDeck) (C:=cut)
    (F:=main) (P:=(loadStep main 4)) (Q:=aim3) (b:=v3) (m:=545) rfl rfl rfl full
#print axioms pass3
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Middle5U16
