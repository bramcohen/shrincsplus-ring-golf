import Uniform2754ChainPrefixProofIndexFinish
import Uniform2754ChainOrderedProofNativeCeiling
import Uniform2754ChainOrderedProofNativeCombinedQ15C0
import Uniform2754ChainOrderedProofNativeCombinedQ15C1
import Uniform2754ChainOrderedProofNativeCombinedQ15C2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false


namespace Nine15
def family : NineFamily 15 :=
  ⟨Memo.FramesQ15T33BP.row,
   Memo.FramesQ15T34BP.row,
   Memo.FramesQ15T35BP.row,
   Memo.FramesQ15T37BP.row,
   Memo.FramesQ15T38BP.row,
   Memo.FramesQ15T39BP.row,
   Memo.FramesQ15T41BP.row,
   Memo.FramesQ15T42BP.row,
   Memo.FramesQ15T43BP.row⟩
def terminals := family.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (terminals p) (selectedSheet 4 p (blockAt p) (p.val%4) u 15) :=
  family.terminalPrices u p hp h

theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (allowRounded 15 (terminals p)) (rounded 15 (terminals p) (selectedSheet 4 p (blockAt p) (p.val%4) u 15)) :=
  family.roundedPrices u p hp h
#print axioms roundedPrices
end Nine15
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
