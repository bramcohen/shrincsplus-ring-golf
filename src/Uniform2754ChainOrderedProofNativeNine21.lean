import Uniform2754ChainPrefixProofIndexFinish
import Uniform2754ChainOrderedProofNativeCeiling
import Uniform2754ChainOrderedProofNativeCombinedQ21C0
import Uniform2754ChainOrderedProofNativeCombinedQ21C1
import Uniform2754ChainOrderedProofNativeCombinedQ21C2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false


namespace Nine21
def family : NineFamily 21 :=
  ⟨Memo.FramesQ21T33BP.row,
   Memo.FramesQ21T34BP.row,
   Memo.FramesQ21T35BP.row,
   Memo.FramesQ21T37BP.row,
   Memo.FramesQ21T38BP.row,
   Memo.FramesQ21T39BP.row,
   Memo.FramesQ21T41BP.row,
   Memo.FramesQ21T42BP.row,
   Memo.FramesQ21T43BP.row⟩
def terminals := family.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (terminals p) (selectedSheet 3 p (blockAt p) (p.val%4) u 21) :=
  family.terminalPrices u p hp h

theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (allowRounded 21 (terminals p)) (rounded 21 (terminals p) (selectedSheet 3 p (blockAt p) (p.val%4) u 21)) :=
  family.roundedPrices u p hp h
#print axioms roundedPrices
end Nine21
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
