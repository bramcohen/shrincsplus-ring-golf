import Uniform2754ChainPrefixProofTrace3U64B0
import Uniform2754ChainPrefixProofTrace3U64B1
import Uniform2754ChainPrefixProofTrace3U64B2
import Uniform2754ChainPrefixProofTrace3U64B3
import Uniform2754ChainPrefixProofTrace3U64B4
import Uniform2754ChainPrefixProofTrace3U64B5
import Uniform2754ChainPrefixProofTrace3U64B6
import Uniform2754ChainPrefixProofTrace3U64B7
import Uniform2754ChainPrefixProofTrace3U64Tail9
import Uniform2754ChainPrefixProofTrace3U64Tail10
import Uniform2754ChainPrefixProofTinyDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U64
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false

theorem terminalReplay (p : Fin 44) (hp : p ∈ activeDates) :
    audit 64 3 (blockAt p) useDeck cuts (partials p) (terminals p) 0 ((blockAt p).val-8) = true := by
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
    audit 64 3 8 useDeck cuts main (meetPage 64 3 terminals partials) 12 8 = true := by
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
    combinedCharge bits 2 2 cuts ≤ 1 := by
  have f : docket 64 3 useDeck cuts terminals partials main result :=
    ⟨terminalPrices h5,terminalReplay,middleReplay,root⟩
  exact finishDirect (cap:=1) (k:=2) (i:=2) (bits:=bits)
    (useDeckOK h4 h5) f (by simpa using tinyDirect)

#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U64
