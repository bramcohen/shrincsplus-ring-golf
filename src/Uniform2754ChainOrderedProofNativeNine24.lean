import Uniform2754ChainPrefixProofIndexFinish
import Uniform2754ChainOrderedProofNativeCeiling
import Uniform2754ChainOrderedProofNativeCombinedQ24C0
import Uniform2754ChainOrderedProofNativeCombinedQ24C1
import Uniform2754ChainOrderedProofNativeCombinedQ24C2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false


namespace Nine24
def family : NineFamily 24 :=
  ⟨Memo.FramesQ24T33BP.row,
   Memo.FramesQ24T34BP.row,
   Memo.FramesQ24T35BP.row,
   Memo.FramesQ24T37BP.row,
   Memo.FramesQ24T38BP.row,
   Memo.FramesQ24T39BP.row,
   Memo.FramesQ24T41BP.row,
   Memo.FramesQ24T42BP.row,
   Memo.FramesQ24T43BP.row⟩
def terminals := family.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (terminals p) (selectedSheet 3 p (blockAt p) (p.val%4) u 24) :=
  family.terminalPrices u p hp h

theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (allowRounded 24 (terminals p)) (rounded 24 (terminals p) (selectedSheet 3 p (blockAt p) (p.val%4) u 24)) :=
  family.roundedPrices u p hp h
#print axioms roundedPrices
end Nine24
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
