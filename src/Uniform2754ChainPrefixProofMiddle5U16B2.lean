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
def aim2 := pad (Higher.advance 16 2 5 6 (useDeck 2) cut (raisePage (loadStep main 3))) 12
private theorem part2x0 : rangeOK v2 aim2 0 42 = true := by decide +kernel
private theorem part2x42 : rangeOK v2 aim2 42 42 = true := by decide +kernel
private theorem part2x84 : rangeOK v2 aim2 84 42 = true := by decide +kernel
private theorem part2x126 : rangeOK v2 aim2 126 42 = true := by decide +kernel
private theorem part2x168 : rangeOK v2 aim2 168 30 = true := by decide +kernel
theorem pass2 : Index.ticket 16 5 6 useDeck cut main (loadStep main 3) 12 2 = true := by
  have full : rangeOK v2 aim2 0 198 = true := (joinParts (total:=198) (joinParts (total:=168) (joinParts (total:=126) (joinParts (total:=84) part2x0 part2x42 rfl rfl) part2x84 rfl rfl) part2x126 rfl rfl) part2x168 rfl rfl)
  exact finishRange (u:=16) (n:=5) (N:=6) (v:=12) (j:=2) (A:=useDeck) (C:=cut)
    (F:=main) (P:=(loadStep main 3)) (Q:=aim2) (b:=v2) (m:=198) rfl rfl rfl full
#print axioms pass2
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Middle5U16
