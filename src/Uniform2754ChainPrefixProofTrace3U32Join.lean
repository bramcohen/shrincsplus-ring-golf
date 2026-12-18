import Uniform2754ChainPrefixProofTrace3U32B0
import Uniform2754ChainPrefixProofTrace3U32B1
import Uniform2754ChainPrefixProofTrace3U32B2
import Uniform2754ChainPrefixProofTrace3U32B3
import Uniform2754ChainPrefixProofTrace3U32B4
import Uniform2754ChainPrefixProofTrace3U32B5
import Uniform2754ChainPrefixProofTrace3U32B6
import Uniform2754ChainPrefixProofTrace3U32B7
import Uniform2754ChainPrefixProofTrace3U32Tail9
import Uniform2754ChainPrefixProofTrace3U32Tail10
import Uniform2754ChainPrefixProofTinyDirect32
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U32
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false

theorem terminalReplay (p : Fin 44) (hp : p ∈ activeDates) :
    audit 32 3 (blockAt p) useDeck cuts (partials p) (terminals p) 0 ((blockAt p).val-8) = true := by
  rw [←twelveSet,List.mem_toFinset] at hp
  simp only [allTwelve,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact suffix37
  · exact suffix38
  · exact suffix39
  · exact suffix40
  · exact suffix41
  · exact suffix42
  · exact suffix43
  · exact suffix44

theorem middleReplay :
    audit 32 3 8 useDeck cuts main (meetPage 32 3 terminals partials) 12 8 = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨?_, pass0⟩
  rw [audit,Bool.and_eq_true]
  refine ⟨?_, pass1⟩
  rw [audit,Bool.and_eq_true]
  refine ⟨?_, pass2⟩
  rw [audit,Bool.and_eq_true]
  refine ⟨?_, pass3⟩
  rw [audit,Bool.and_eq_true]
  refine ⟨?_, pass4⟩
  rw [audit,Bool.and_eq_true]
  refine ⟨?_, pass5⟩
  rw [audit,Bool.and_eq_true]
  refine ⟨?_, pass6⟩
  rw [audit,Bool.and_eq_true]
  exact ⟨rfl,pass7⟩

theorem row (h4 : Agrees Block4N3.table 3 16 2)
    (h5 : Agrees Block5N3.table 3 16 8) (bits : ℕ) :
    combinedCharge bits 1 2 cuts ≤ 6 := by
  have f : docket 32 3 useDeck cuts terminals partials main result :=
    ⟨terminalPrices h5,terminalReplay,middleReplay,root⟩
  exact finishDirect (cap:=6) (k:=1) (i:=2) (bits:=bits)
    (useDeckOK h4 h5) f (by simpa using tinyDirect32)

#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U32
