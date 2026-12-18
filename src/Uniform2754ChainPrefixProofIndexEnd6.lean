import Uniform2754ChainPrefixProofIndexFinish
import Uniform2754ChainOrderedProofNativeQ6RaisedReady
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.End6
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false

def terminals (p : Fin 44) : PartialPage :=
  if p.val=32 then Memo.FramesQ6T33BP.inputs else
  if p.val=33 then Memo.FramesQ6T34BP.inputs else
  if p.val=34 then Memo.FramesQ6T35BP.inputs else
  if p.val=35 then Memo.FramesQ6T36BP.inputs else
  if p.val=36 then Memo.FramesQ6T37BP.inputs else
  if p.val=37 then Memo.FramesQ6T38BP.inputs else
  if p.val=38 then Memo.FramesQ6T39BP.inputs else
  if p.val=39 then Memo.FramesQ6T40BP.inputs else
  if p.val=40 then Memo.FramesQ6T41BP.inputs else
  if p.val=41 then Memo.FramesQ6T42BP.inputs else
  if p.val=42 then Memo.FramesQ6T43BP.inputs else
  if p.val=43 then Memo.FramesQ6T44BP.inputs else
  fromRows [] []

theorem terminalPrices (u : ℕ) (h5 : Agrees Block5N6.table 6 16 8) (p : Fin 44) (hp : p ∈ activeDates) :
    Kernel.Sparse.Checks (terminals p) (readySheet p (blockAt p) (p.val%4) u 6) := by
  rw [←twelveSet,List.mem_toFinset] at hp
  simp only [allTwelve,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Memo.FramesQ6T33BP.ready u
  · exact Memo.FramesQ6T34BP.ready u
  · exact Memo.FramesQ6T35BP.ready u
  · exact Memo.FramesQ6T36BP.ready u h5
  · exact Memo.FramesQ6T37BP.ready u
  · exact Memo.FramesQ6T38BP.ready u
  · exact Memo.FramesQ6T39BP.ready u
  · exact Memo.FramesQ6T40BP.ready u h5
  · exact Memo.FramesQ6T41BP.ready u
  · exact Memo.FramesQ6T42BP.ready u
  · exact Memo.FramesQ6T43BP.ready u
  · exact Memo.FramesQ6T44BP.ready u h5

#print axioms terminalPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.End6

