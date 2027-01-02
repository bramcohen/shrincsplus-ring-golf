import SignLogCapPairHead2752
import SignLogMatchedWalk2752
import SignLogCapPairStore2752

namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
open TopTwins (charge endWord)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

theorem scan_new (oracle : Hash) (pc : s.pc = loc (l.seek) (90+43))
    (h : TopTwins.Layout s n) :
    ∃ t k, Prefix image oracle ownerStop s t (k+charge (s.getReg .x7)) ∧
      TracePrefix oracle ownerStop s t (k+charge (s.getReg .x7)) [] ∧ k ≤ 7*n+2 ∧
      OwnerMatched.Scanned (l.seek) 90 s t n := by
  let base := loc (l.seek) (90+43)
  let xs := TopTwins.code.take 11
  have localCode : TopTwins.ScanAt (slice base xs) base :=
    slice_at (by unfold base; cases l <;> decide) (by unfold base; cases l <;> decide)
      (by unfold base xs; cases l <;> decide)
  have placed : TopTwins.ScanAt image base := by
    unfold base
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ a : MachineState, base.toNat ≤ a.pc.toNat →
      a.pc.toNat < base.toNat + 4 * xs.length → ¬ ownerStop a := by
    intro a lo hi
    have band := And.intro lo hi
    unfold base xs at band
    rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨u,k,loop,bound,atEnd,kept,out⟩ := h.toReady.scan_shared localCode pc
  obtain ⟨p,q⟩ := (slice_run placed clear loop).2.sound oracle
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  have pos : u.pc = loc (l.seek) (90+54) := atEnd.trans (OwnerMatched.shift 11)
  obtain ⟨t,steps,w⟩ := OwnerMatched.finish (site l) pos frame
  have ok : OwnerWalk.test (tailBlocks l) 6 u.pc := by rw [pos]; cases l <;> decide +kernel
  have done := (OwnerWalk.transfer (tail_old l) (tail_new l) ok steps (charge_le' _)).2
  rw [kept .x7 (by decide)] at done
  obtain ⟨r,c⟩ := done.sound oracle
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,k,p.trans r,q.trans c,bound,by rw [w.pc,kept .x7 (by decide)],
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
open LogHeads (Agree)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

open Matched (restore restore_agree outcome_agree)

theorem scanned_restore {v v' t : MachineState} (A : Agree v v')
    (d : OwnerMatched.Scanned (l.seek) 90 v' t n) :
    OwnerMatched.Scanned (l.seek) 90 v (restore v t) n := by
  have e4 := A.regs .x4 (by decide) (by decide)
  have e7 := A.regs .x7 (by decide) (by decide)
  have e8 := A.regs .x8 (by decide) (by decide)
  have g (r : Reg) (h1 : r ≠ .x1) (h9 : r ≠ .x9) : (restore v t).getReg r = t.getReg r :=
    ((restore_agree v t).regs r h1 h9).symm
  obtain ⟨y,out,flag,mem⟩ := d.scan
  refine ⟨?_,?_,?_,?_,?_,⟨y,outcome_agree A out,?_,?_⟩⟩
  · rw [show (restore v t).pc = t.pc from rfl,d.pc,e7]
  · intro r hr
    by_cases h1 : r = .x1
    · subst r; unfold restore
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),MachineState.getReg_setReg_eq (by decide)]
    by_cases h9 : r = .x9
    · subst r; unfold restore
      rw [MachineState.getReg_setReg_eq (by decide)]
    rw [g r h1 h9,d.regs r hr,A.regs r h1 h9]
  · rw [g _ (by decide) (by decide),d.cursor,e7,e8]
  · rw [show (restore v t).getMem = t.getMem from rfl,← e4,d.start,A.getMem]
  · rw [show (restore v t).getMem = t.getMem from rfl,← e4,d.newEnd,e8]
  · rw [g _ (by decide) (by decide),flag]
  · intro z hz
    exact mem z (by rw [e4]; exact hz)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
open TopHash (pairState PairReady)
open OwnerMatched (at_entry request)
open LogHeads (Agree)
open Matched (restore restore_agree)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}



theorem reply_new (pc : s.pc = loc (l.seek) 90) (pair : PairReady s)
    (table : HT3.Matched.Table s n m) (deep : TopHash.parent s ≠ s.getReg .x6) (a : BitVec 256) :
    ∃ v u, Steps image (writeHash (pairState s (codeBase l)) a) 33 51 u ∧
      Quiet image ownerStop (writeHash (pairState s (codeBase l)) a) u 33 ∧
      u.pc = loc (l.seek) (90 + 43) ∧ HT3.Matched.Fresh s v a n m ∧
      OwnerMatched.Receipt s v a ∧ Agree v u := by
  obtain ⟨run,next,data⟩ := pair.reply_shared (site l).pair (pc.trans at_entry.symm) a
  obtain ⟨space,_,_⟩ := table.space.move data.toFrame
  have pos : (writeHash (pairState s (codeBase l)) a).pc = loc (l.seek) (90+14) := by
    change codeBase l + 188 + 4 = _
    rw [← OwnerMatched.shift 14,← at_entry,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have test : OwnerWalk.test (headBlocks l) 11 (writeHash (pairState s (codeBase l)) a).pc := by
    rw [pos]; cases l <;> decide +kernel
  obtain ⟨r1,q1⟩ := OwnerWalk.transfer (head_old l) (head_new l) test run le_rfl
  have small : MEMORY_BYTES < 2^64 := by decide
  have lo := table.space.nodeFrame.lo
  have hi := table.space.nodeFrame.hi
  have deep' : TopHash.parent (TopHash.pairResult s (codeBase l) a) ≠
      (TopHash.pairResult s (codeBase l) a).getReg .x6 := by
    have x4e : (TopHash.pairResult s (codeBase l) a).getReg .x4 = s.getReg .x4 :=
      data.toFrame.regs .x4 (by decide)
    have x6e : (TopHash.pairResult s (codeBase l) a).getReg .x6 = s.getReg .x6 :=
      data.toFrame.regs .x6 (by decide)
    have me : (TopHash.pairResult s (codeBase l) a).getMem (s.getReg .x4 + 16) =
        s.getMem (s.getReg .x4 + 16) := data.toFrame.mem (s.getReg .x4 + 16)
      (.inr (by rw [BitVec.toNat_add_of_lt (by change _ + 16 < _; omega)]; change _ ≤ _ + 16; omega))
    unfold TopHash.parent
    rw [x4e,me,x6e]
    exact deep
  obtain ⟨r2,q2,A⟩ := store_plain space next deep'
  obtain ⟨t,old,tpc,f,r⟩ := OwnerMatched.reply (site l) pc pair table a
  have e : t = TopHash.stored (TopHash.pairResult s (codeBase l) a) (codeBase l) :=
    Steps.det old (run.trans (space.steps_shared (site l).pair next))
  subst e
  exact ⟨_,_,r1.trans r2,LogHeads.StoreSite.Quiet.join q1 q2,A.pc.trans tpc,f,r,A⟩

theorem nonroot_new (h : Hash) (pc : s.pc = loc (l.seek) 90)
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) :
    ∃ v t k, Prefix image h ownerStop s t k ∧ TracePrefix h ownerStop s t k [request s] ∧
      k ≤ 7*n+55 ∧
      OwnerMatched.Inserted (l.seek) 90 s (restore v t) (h (request s)) n m ∧
      Agree (restore v t) t := by
  obtain ⟨p,q⟩ := pair_call' h pc pair
  obtain ⟨v,u,_,quiet,upc,f,r,A⟩ := reply_new pc pair table deep (h (request s))
  obtain ⟨x,y⟩ := quiet.sound h
  obtain ⟨t,k,last,trace,bound,done⟩ := scan_new h upc (layout_agree A f.layout)
  refine ⟨v,t,_,(p.trans x).trans last,(q.trans y).trans trace,?_,
    OwnerMatched.insert table f r (scanned_restore A done),restore_agree v t⟩
  have := charge_le' (u.getReg .x7)
  omega
end

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
