import Uniform2754ChainPrefixProofIndexFinish
import Uniform2754ChainOrderedProofNativeCeiling
import Uniform2754ChainOrderedProofNativeCombinedQ8C0
import Uniform2754ChainOrderedProofNativeCombinedQ8C1
import Uniform2754ChainOrderedProofNativeCombinedQ8C2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false

namespace Nine8
def terminals (p : Fin 44) : PartialPage :=
  if p.val=32 then fromRows Memo.FramesQ8T33BP.kept Memo.FramesQ8T33BP.other else
  if p.val=33 then fromRows Memo.FramesQ8T34BP.kept Memo.FramesQ8T34BP.other else
  if p.val=34 then fromRows Memo.FramesQ8T35BP.kept Memo.FramesQ8T35BP.other else
  if p.val=36 then fromRows Memo.FramesQ8T37BP.kept Memo.FramesQ8T37BP.other else
  if p.val=37 then fromRows Memo.FramesQ8T38BP.kept Memo.FramesQ8T38BP.other else
  if p.val=38 then fromRows Memo.FramesQ8T39BP.kept Memo.FramesQ8T39BP.other else
  if p.val=40 then fromRows Memo.FramesQ8T41BP.kept Memo.FramesQ8T41BP.other else
  if p.val=41 then fromRows Memo.FramesQ8T42BP.kept Memo.FramesQ8T42BP.other else
  if p.val=42 then fromRows Memo.FramesQ8T43BP.kept Memo.FramesQ8T43BP.other else
  fromRows [] []

theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (terminals p) (readySheet p (blockAt p) (p.val%4) u 8) := by
  rw [←twelveSet,List.mem_toFinset] at hp
  simp only [allTwelve,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fromRowsOK Memo.FramesQ8T33BP.kept Memo.FramesQ8T33BP.other (Memo.FramesQ8T33BP.keptEq u) (Memo.FramesQ8T33BP.otherEq u)
  · exact fromRowsOK Memo.FramesQ8T34BP.kept Memo.FramesQ8T34BP.other (Memo.FramesQ8T34BP.keptEq u) (Memo.FramesQ8T34BP.otherEq u)
  · exact fromRowsOK Memo.FramesQ8T35BP.kept Memo.FramesQ8T35BP.other (Memo.FramesQ8T35BP.keptEq u) (Memo.FramesQ8T35BP.otherEq u)
  · exact (h rfl).elim
  · exact fromRowsOK Memo.FramesQ8T37BP.kept Memo.FramesQ8T37BP.other (Memo.FramesQ8T37BP.keptEq u) (Memo.FramesQ8T37BP.otherEq u)
  · exact fromRowsOK Memo.FramesQ8T38BP.kept Memo.FramesQ8T38BP.other (Memo.FramesQ8T38BP.keptEq u) (Memo.FramesQ8T38BP.otherEq u)
  · exact fromRowsOK Memo.FramesQ8T39BP.kept Memo.FramesQ8T39BP.other (Memo.FramesQ8T39BP.keptEq u) (Memo.FramesQ8T39BP.otherEq u)
  · exact (h rfl).elim
  · exact fromRowsOK Memo.FramesQ8T41BP.kept Memo.FramesQ8T41BP.other (Memo.FramesQ8T41BP.keptEq u) (Memo.FramesQ8T41BP.otherEq u)
  · exact fromRowsOK Memo.FramesQ8T42BP.kept Memo.FramesQ8T42BP.other (Memo.FramesQ8T42BP.keptEq u) (Memo.FramesQ8T42BP.otherEq u)
  · exact fromRowsOK Memo.FramesQ8T43BP.kept Memo.FramesQ8T43BP.other (Memo.FramesQ8T43BP.keptEq u) (Memo.FramesQ8T43BP.otherEq u)
  · exact (h rfl).elim

theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (allowRounded 8 (terminals p)) (rounded 8 (terminals p) (readySheet p (blockAt p) (p.val%4) u 8)) :=
  allowRoundedOK 8 (terminalPrices u p hp h)
#print axioms roundedPrices
end Nine8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
