import SignLogCapPairHead2752
import SignLogCapWalkPair2752
import SignLogCapPairSharp2752

namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
open TopTwins (endWord)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

theorem paidScan (pc : s.pc = loc (l.seek) (90+43)) (h : TopTwins.Layout s n) :
    ∃ t k, Steps image s k k t ∧ k ≤ 7*n+8 ∧ OwnerMatched.Scanned l.seek 90 s t n := by
  let base := loc (l.seek) (90+43)
  have placed : TopTwins.ScanAt image base := by
    unfold base
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  obtain ⟨u,k,loop,bound,atEnd,kept,out⟩ := h.toReady.scan_shared placed pc
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  have pos : u.pc = loc (l.seek) (90+54) := atEnd.trans (OwnerMatched.shift 11)
  obtain ⟨t,steps,w⟩ := OwnerMatched.finish (site l) pos frame
  have ok : OwnerWalk.test (tailBlocks l) 6 u.pc := by rw [pos]; cases l <;> decide +kernel
  have done := (OwnerWalk.transfer (tail_old l) (tail_new l) ok steps (charge_le' _)).1
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,_,loop.trans done,by have := charge_le' (u.getReg .x7); omega,by rw [w.pc,kept .x7 (by decide)],
    kept.trans w.regs (fun _ h => h) (by decide),?_,?_,?_,u,out,w.regs _ (by decide),?_⟩
  · rw [w.cursor,kept .x7 (by decide),kept .x8 (by decide)]
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro z hz
    rw [w.mem,kept .x4 (by decide),if_neg hz]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
open TopHash (PairReady)
open OwnerMatched (request)
open LogHeads (Agree)
open Matched (restore_agree)
open LogCap.OwnerWalk (Leg)
variable {l : Tree} {s : MachineState} {n m : Nat}

theorem paidDeep (h : Hash) (pc : s.pc = loc l.seek 90)
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat) :
    ∃ t tw, Leg h s t 1 (7*n+72) ∧ LogHeap.Logical.Stored s t (h (request s)) n m tw ∧
      LogHeap.Logical.TwinSpec s (h (request s)) n tw ∧
      ∃ r, OwnerMatched.Inserted l.seek 90 s r (h (request s)) n m ∧ Agree r t := by
  have first := paidCall h pc pair
  obtain ⟨v,u,reply,_,upc,f,r,A⟩ := reply_new pc pair table deep (h (request s))
  obtain ⟨t,k,last,bound,done⟩ := paidScan upc (layout_agree A f.layout)
  obtain ⟨tw,st,spec,ins⟩ := OwnerMatched.insert_sharp table f r (scanned_restore A done) low
  have run := (first.trans (Leg.steps h reply)).trans (Leg.steps h last)
  exact ⟨t,tw,run.weaken le_rfl (by omega),stored_agree st (restore_agree v t),
    spec,_,ins,restore_agree v t⟩
end

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
