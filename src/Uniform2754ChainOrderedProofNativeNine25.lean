import Uniform2754ChainPrefixProofIndexFinish
import Uniform2754ChainOrderedProofNativeCeiling
import Uniform2754ChainOrderedProofNativeCombinedQ25C0
import Uniform2754ChainOrderedProofNativeCombinedQ25C1
import Uniform2754ChainOrderedProofNativeCombinedQ25C2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false


namespace Nine25
def family : NineFamily 25 :=
  ⟨Memo.FramesQ25T33BP.row,
   Memo.FramesQ25T34BP.row,
   Memo.FramesQ25T35BP.row,
   Memo.FramesQ25T37BP.row,
   Memo.FramesQ25T38BP.row,
   Memo.FramesQ25T39BP.row,
   Memo.FramesQ25T41BP.row,
   Memo.FramesQ25T42BP.row,
   Memo.FramesQ25T43BP.row⟩
def terminals := family.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (terminals p) (selectedSheet 3 p (blockAt p) (p.val%4) u 25) :=
  family.terminalPrices u p hp h

theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (allowRounded 25 (terminals p)) (rounded 25 (terminals p) (selectedSheet 3 p (blockAt p) (p.val%4) u 25)) :=
  family.roundedPrices u p hp h
#print axioms roundedPrices
end Nine25
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
