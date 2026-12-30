import SignLogCapPairRestore2752
import SignLogCapPairStore2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
open LogHeads (Agree)
open Matched (restore restore_agree)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

/-- From the HASH answer: the shared reply in the earlier image (11 steps), then the store site
(22 steps). `v` is the earlier reply result, so `Fresh` and `Receipt` hold for it. -/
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

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
