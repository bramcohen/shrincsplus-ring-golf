import SignLogCapMomentPaidA5Chain2752
import SignLogCapMomentSharedHistoryRows2752

/-! The bank and retry data at the physical paid failure handler.
See docs/reduction/SharedPaidBankFailure2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.LogCap (Carry permitted_off_message)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed judgeIndex)
open Alias29.U2752.LogCap.Price (TimedCalls)
open Alias29.U2752.Signer.Scan.Attached (Layer revealSteps advanceCost)
open Uniform2754.Calls.Digest (Stage)
open Issue (Prefix observe ownerStop)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

structure PaidFailure (x : Paid) (f : Stage) (t : MachineState) : Prop where
  site : FailureAt' t x.p f
  base : t.getReg .x2 = 0x18d0
  ix : t.getMem 0x18d0 = BitVec.ofNat 64 (x.i + 1)
  paid : (t.getMem 0x18d8).toNat = x.j + 1
  both : Both x.fs t
  carry : Carry x.entry x.tree x.h (Signer.TopTokens.mark x.roots) t
  bank : BankFrom x.old t

def VisitedQueries (p : Uniform2752.Digest.Place) (lo hi : ℕ) (qs : List Query) : Prop :=
  ∀ q ∈ qs, ∃ l, lo ≤ l ∧ l ≤ hi ∧ permitted (addr l p) q

theorem VisitedQueries.prepend {x : Paid} {l : Layer} {lo : ℕ} {qs rs : List Query}
    (body : heapAllowed x.p l qs) (rank : lo ≤ judgeIndex l - 1)
    (tail : VisitedQueries x.p lo (judgeIndex l - 1) rs) :
    VisitedQueries x.p lo (judgeIndex l) (qs ++ rs) := by
  have larger := Nat.sub_le (judgeIndex l) 1
  intro q hq
  rcases List.mem_append.mp hq with left | right
  · exact ⟨judgeIndex l,rank.trans larger,le_rfl,body q left⟩
  · obtain ⟨k,low,high,allowed⟩ := tail q right
    exact ⟨k,low,high.trans larger,allowed⟩

def PaidHandlerStop (x : Paid) (hi : ℕ) (s : MachineState) : Prop :=
  ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
    (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
    ((issued t = true ∧ VisitedQueries x.p 0 hi qs) ∨
      ∃ f, PaidFailure x f t ∧ failureRow f ≤ hi ∧ VisitedQueries x.p (failureRow f) hi qs ∧
        PassedRange x.h x.v x.p (failureRow f) hi)

theorem PaidHandlerStop.prepend {x : Paid} {l : Layer} {s t : MachineState} {qs : List Query}
    (body : TimedCalls x.h image s t qs) (allowed : heapAllowed x.p l qs)
    (off : ∀ q ∈ qs, q ∉ Set.range (message x.entry))
    (passed : NormalizedPass x.h x.v x.p l)
    (end_ : PaidHandlerStop x (judgeIndex l - 1) t) : PaidHandlerStop x (judgeIndex l) s := by
  obtain ⟨v,rs,tail,quiet,ending⟩ := end_
  refine ⟨v,qs++rs,body.trans tail,?_,?_⟩
  · intro q hq
    exact (List.mem_append.mp hq).elim (off q) (quiet q)
  · rcases ending with ⟨issued,visits⟩ | ⟨f,failed,rank,visits,earlier⟩
    · exact .inl ⟨issued,VisitedQueries.prepend allowed (Nat.zero_le _) visits⟩
    · exact .inr ⟨f,failed,rank.trans (Nat.sub_le _ _),VisitedQueries.prepend allowed rank visits,
      PassedRange.prepend passed earlier⟩

theorem a5_lower_failure_timed {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (miss : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc ≠ successPC l) :
    ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
      heapAllowed x.p l qs ∧ (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      PaidFailure x (failedStage (LogCap.lowerRow l)) t := by
  obtain ⟨t,qs,report,frame,bank,aligned,trace,allowed,off⟩ := a5_report_timed launch entry x.h
  have zero : t.getReg .x10 = 0 := by
    rcases aligned with ⟨zero,_⟩ | ⟨_,_,_,_,_,left,_⟩
    · exact zero
    · exact (miss left.finish.1).elim
  let row := LogCap.lowerRow l
  have back : LogCap.Back x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i x.j x.p row t :=
    LogCap.lower_back x.scan entry.req report (frame.counts entry.counts)
  obtain ⟨v,run,pc,sp,keep⟩ := LogCap.caller_zero row t back.pc zero
  have considered : SavedFor v x.p (failedStage row) := by
    have saved := back.saved
    dsimp only [row] at saved ⊢
    cases l <;> simp only [LogCap.lowerRow,failedStage,SavedFor,keep] <;> exact saved
  have atHandler : v.pc = failurePC (failedStage row) :=
    pc.trans (by dsimp only [row]; cases l <;> rfl)
  have tape : TimedCalls x.h image s v qs := by
    simpa only [List.append_nil] using trace.trans (TimedCalls.of_steps run)
  have failed : PaidFailure x (failedStage row) v := by
    refine ⟨⟨atHandler,considered⟩,sp.trans back.base,(keep _).trans back.ix,?_,
      back.both.frame (fun q _ => keep q),back.carry.transfer (fun q _ => keep q),
      bank.extend (fun q _ _ => keep q)⟩
    rw [keep,back.paid]
  exact ⟨v,qs,tape,allowed,off,failed⟩

theorem a5_lower_paid_handler {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (miss : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc ≠ successPC l) :
    PaidHandlerStop x (judgeIndex l) s := by
  obtain ⟨v,qs,tape,allowed,off,failed⟩ := a5_lower_failure_timed launch entry miss
  have number : failureRow (failedStage (LogCap.lowerRow l)) = judgeIndex l := by cases l <;> rfl
  refine ⟨v,qs,tape,off,.inr ⟨_,failed,number.le,?_,?_⟩⟩
  · exact fun q hq => ⟨judgeIndex l,number.le,le_rfl,allowed q hq⟩
  · intro row low high
    omega

private theorem owner_retry_frame {s t : MachineState} (frame : LowerFrame s t)
    (counts : countFrame s t) : ∀ q, LogCap.OwnerStart.saved q → t.getMem q = s.getMem q := by
  intro q hq
  rcases hq with (saved|count)|history|ix|paid|place
  · rcases saved with retry|path|seed|pack
    · exact frame.route q (.inl retry)
    · exact frame.route q (.inr (.inr (.inl (.inl path))))
    · exact frame.route q (.inr (.inr (.inl (.inr (.inl seed)))))
    · exact frame.route q (.inr (.inr (.inl (.inr (.inr pack)))))
  · exact counts q count
  · rcases history with first|second|⟨k,room,rfl⟩
    · exact frame.route.retry q (.inr (.inl first))
    · exact frame.route.retry q (.inr (.inr second))
    · exact frame.log k room
  · subst q
    exact frame.route.counter _ (by unfold Signer.Scan.Attached.Route.Counter; decide)
  · subst q
    exact frame.route.counter _ (by unfold Signer.Scan.Attached.Route.Counter; decide)
  · subst q
    exact frame.route.index_word

theorem PaidFailure.ofOwnerReturn {x : Paid} {d s t : MachineState}
    (ring : Signer.Scan.Attached.Route.Ring Signer.Scan.retryExtra x.old d x.p x.n x.k s)
    (table : LogCap.HasCounts s) (bank : BankFrom x.old s)
    (pc : t.pc = 0x8ce8) (base : t.getReg .x2 = 0x18d0) (frame : LowerFrame s t)
    (counts : countFrame s t) (kept : Retained.Kept s t) : PaidFailure x .owner t := by
  have retry := (LogCap.OwnerStart.from_ring x.scan ring table).move (owner_retry_frame frame counts)
  exact ⟨⟨pc,retry.pos⟩,base,retry.ix,retry.paid,retry.both,retry.carry,bank.move kept⟩

theorem a5_owner_paid_handler {x : Paid} {d w u z : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u)
    (tail : Prefix image x.h (PathWindow.nextStop .ht0) u z (revealSteps .ht0 + advanceCost .ht0)) :
    PaidHandlerStop x 0 z := by
  obtain ⟨s,t,qs,pre,ring,table,bank,trace,allowed,ending⟩ :=
    launch_owner_timed_stop_kept launch ready (startupBanksOfPaid x).2
  change Prefix image x.h ownerStop u z 359 at tail
  have same := prefix_end_eq tail pre
  subst s
  have off : ∀ q ∈ qs, q ∉ Set.range (message x.entry) :=
    fun q hq => permitted_off_message (allowed q hq) x.entry
  have visits : VisitedQueries x.p 0 0 qs := fun q hq => ⟨0,le_rfl,le_rfl,allowed q hq⟩
  rcases ending with typed | ⟨pc,base,frame,counts,keep⟩
  · obtain ⟨v,_,path,dry,_,success,_⟩ := packed x.h t typed
    have tape : TimedCalls x.h image z v qs := by
      simpa only [List.append_nil] using trace.trans (TimedCalls.of_stopped path dry)
    exact ⟨v,qs,tape,off,.inl ⟨success,visits⟩⟩
  · have failure := PaidFailure.ofOwnerReturn ring table bank pc base frame counts keep
    exact ⟨t,qs,trace,off,.inr ⟨.owner,failure,le_rfl,visits,?_⟩⟩
    intro l low high
    omega

theorem a5_paid_handlers {x : Paid} {d w : MachineState} (launch : Launch x d w) :
    PaidHandlerStop x 3 w :=
  a5_stage_chain_of launch (PaidHandlerStop x) PaidHandlerStop.prepend
    (fun entry miss => a5_lower_paid_handler launch entry miss)
    (fun ready tail => a5_owner_paid_handler launch ready tail)

#print axioms a5_lower_paid_handler
#print axioms a5_owner_paid_handler
#print axioms a5_paid_handlers

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
