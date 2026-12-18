import Uniform2754ChainPrefixProofTrace3U16Deck
import Uniform2754ChainPrefixProofTrace3U16
import Uniform2754ChainOrderedProofNativeQ3T33
import Uniform2754ChainOrderedProofNativeQ3T34
import Uniform2754ChainOrderedProofNativeQ3T35
import Uniform2754ChainOrderedProofNativeQ3T36
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false

def terminals (p : Fin 44) : PartialPage :=
  if p.val=32 then fromRows Memo.Q3T33.kept Memo.Q3T33.other else
  if p.val=33 then fromRows Memo.Q3T34.kept Memo.Q3T34.other else
  if p.val=34 then fromRows Memo.Q3T35.kept Memo.Q3T35.other else
  if p.val=35 then fromRows Memo.Q3T36.kept Memo.Q3T36.other else
  if p.val=36 then fromRows Memo.Q3T37.kept Memo.Q3T37.other else
  if p.val=37 then fromRows Memo.Q3T38.kept Memo.Q3T38.other else
  if p.val=38 then fromRows Memo.Q3T39.kept Memo.Q3T39.other else
  if p.val=39 then fromRows Memo.Q3T40.kept Memo.Q3T40.other else
  if p.val=40 then fromRows Memo.Q3T41.kept Memo.Q3T41.other else
  if p.val=41 then fromRows Memo.Q3T42.kept Memo.Q3T42.other else
  if p.val=42 then fromRows Memo.Q3T43.kept Memo.Q3T43.other else
  if p.val=43 then fromRows Memo.Q3T44.kept Memo.Q3T44.other else
  fromRows [] []

theorem terminalPrices (h5 : Agrees Block5N3.table 3 16 8) (p : Fin 44) (hp : p ∈ activeDates) :
    Kernel.Sparse.Checks (terminals p) (readySheet p (blockAt p) (p.val%4) 16 3) := by
  rw [←twelveSet,List.mem_toFinset] at hp
  simp only [allTwelve,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fromRowsOK Memo.Q3T33.kept Memo.Q3T33.other (Memo.Q3T33.keptEq 16) (Memo.Q3T33.otherEq 16)
  · exact fromRowsOK Memo.Q3T34.kept Memo.Q3T34.other (Memo.Q3T34.keptEq 16) (Memo.Q3T34.otherEq 16)
  · exact fromRowsOK Memo.Q3T35.kept Memo.Q3T35.other (Memo.Q3T35.keptEq 16) (Memo.Q3T35.otherEq 16)
  · exact fromRowsOK Memo.Q3T36.kept Memo.Q3T36.other (Memo.Q3T36.keptEq 16 h5) (Memo.Q3T36.otherEq 16 h5)
  · exact fromRowsOK Memo.Q3T37.kept Memo.Q3T37.other (Memo.Q3T37.keptEq 16) (Memo.Q3T37.otherEq 16)
  · exact fromRowsOK Memo.Q3T38.kept Memo.Q3T38.other (Memo.Q3T38.keptEq 16) (Memo.Q3T38.otherEq 16)
  · exact fromRowsOK Memo.Q3T39.kept Memo.Q3T39.other (Memo.Q3T39.keptEq 16) (Memo.Q3T39.otherEq 16)
  · exact fromRowsOK Memo.Q3T40.kept Memo.Q3T40.other (Memo.Q3T40.keptEq 16 h5) (Memo.Q3T40.otherEq 16 h5)
  · exact fromRowsOK Memo.Q3T41.kept Memo.Q3T41.other (Memo.Q3T41.keptEq 16) (Memo.Q3T41.otherEq 16)
  · exact fromRowsOK Memo.Q3T42.kept Memo.Q3T42.other (Memo.Q3T42.keptEq 16) (Memo.Q3T42.otherEq 16)
  · exact fromRowsOK Memo.Q3T43.kept Memo.Q3T43.other (Memo.Q3T43.keptEq 16) (Memo.Q3T43.otherEq 16)
  · exact fromRowsOK Memo.Q3T44.kept Memo.Q3T44.other (Memo.Q3T44.keptEq 16 h5) (Memo.Q3T44.otherEq 16 h5)

#print axioms terminalPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
