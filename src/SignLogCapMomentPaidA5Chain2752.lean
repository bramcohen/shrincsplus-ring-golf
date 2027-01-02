import SignLogCapMomentPaidA5LowerTrace2752
import SignLogCapMomentPaidOwnerLastStop2752
import SignLogCapMomentSharedPassData2752

/-! Join the exact framed handoffs to the actual Owner ring.
See docs/reduction/SharedPaidA5Chain2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.LogCap (ScanAt extra installed owner_failure_handler_to_reject)
open Alias29.U2752.LogCap.Price (TimedCalls)
open Alias29.U2752.Signer.Scan (retryExtra)
open Alias29.U2752.Signer.Scan.Attached (Layer revealSteps advanceCost)
open Alias29.U2752.Signer.Scan.Attached.Route (Request Report Ring)
open Issue (Prefix observe ownerStop)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed judgeIndex)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

theorem prefix_end_eq {im : Image} {h : Hash} {C : MachineState → Prop}
    {s t u : MachineState} {n : ℕ} (left : Prefix im h C s t n) (right : Prefix im h C s u n) : t = u := by
  have l := left 0
  have r := right 0
  rw [Nat.zero_add] at l r
  exact congrArg Prod.fst (l.symm.trans r)

/-- The succeeding HT1 entry is at the endpoint of the exact HT2 suffix. -/
theorem ht1_entry_at_handoff {x : Paid} {d w u z : MachineState} {y : ℕ}
    (ready : nextReady x d w .ht2 y u)
    (tail : Prefix image x.h (PathWindow.nextStop .ht2) u z (revealSteps .ht2 + advanceCost .ht2)) :
    Entry x d w .ht1 y u z := by
  obtain ⟨s,v,prior,step⟩ := ready
  have same := prefix_end_eq tail step.2.2.1
  subst v
  change s = w at prior
  subst s
  exact ⟨(banksOfStep step).1,(banksOfStep step).2,⟨y,u,step⟩,step.2.2.2.2.1,
    step.2.2.2.2.2.2.1,⟨567,step.2.2.1,by decide⟩,step.2.2.2.1,.inr step.2.2.2.2.2.1⟩

/-- The succeeding HT0 entry is at the endpoint of the exact HT1 suffix. -/
theorem ht0_entry_at_handoff {x : Paid} {d w u z : MachineState} {y : ℕ}
    (ready : nextReady x d w .ht1 y u)
    (tail : Prefix image x.h (PathWindow.nextStop .ht1) u z (revealSteps .ht1 + advanceCost .ht1)) :
    Entry x d w .ht0 y u z := by
  obtain ⟨s,v,prior,step⟩ := ready
  have same := prefix_end_eq tail step.2.2.1
  subst v
  obtain ⟨y',u',two⟩ := prior
  exact ⟨(banksOfStep step).1,(banksOfStep step).2,⟨y',u',s,y,u,two,step⟩,step.2.2.2.2.1,
    step.2.2.2.2.2.2.1,⟨346,step.2.2.1,by decide⟩,step.2.2.2.1,.inr step.2.2.2.2.2.1⟩

/-- The paid tape ends before a terminal ECALL or at the physical reject entry. -/
def PaidStageStop (x : Paid) (s : MachineState) : Prop :=
  ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
    (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧ (t.pc = 0x136c ∨ issued t = true)

theorem PaidStageStop.prepend {x : Paid} {s t : MachineState} {qs : List Query}
    (body : TimedCalls x.h image s t qs)
    (off : ∀ q ∈ qs, q ∉ Set.range (message x.entry))
    (end_ : PaidStageStop x t) : PaidStageStop x s := by
  obtain ⟨v,rs,tail,quiet,ending⟩ := end_
  refine ⟨v,qs++rs,body.trans tail,?_,ending⟩
  intro q hq
  exact (List.mem_append.mp hq).elim (off q) (quiet q)

/-- A failed A5 row follows its actual scan-free report to last-level rejection. -/
theorem a5_lower_paid_reject {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s) (last : x.j = 14)
    (miss : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc ≠ successPC l) :
    PaidStageStop x s := by
  obtain ⟨t,qs,report,frame,_,aligned,trace,_,off⟩ := a5_report_timed launch entry x.h
  have zero : t.getReg .x10 = 0 := by
    rcases aligned with ⟨zero,_⟩ | ⟨_,_,_,_,_,left,_⟩
    · exact zero
    · exact (miss left.finish.1).elim
  have scan : ScanAt x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i 14 x.old := by
    simpa only [last] using x.scan
  have req : Request extra x.old d x.p (2^25-(x.i+1)) (26-(14+1)) l s := by
    simpa only [Paid.n, Paid.k, last] using entry.req
  have back := LogCap.lower_back scan req report (frame.counts entry.counts)
  obtain ⟨v,_,_,steps,pc⟩ := back.last_miss_steps installed (.inl zero)
  have body : TimedCalls x.h image s v qs := by
    simpa only [List.append_nil] using trace.trans (TimedCalls.of_steps steps)
  exact ⟨v,qs,body,off,.inl pc⟩

/-- The ring found by the paired search is the one reached by the exact HT0 suffix. -/
theorem a5_owner_paid_stop {x : Paid} {d w u z : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u)
    (tail : Prefix image x.h (PathWindow.nextStop .ht0) u z (revealSteps .ht0 + advanceCost .ht0))
    (last : x.j = 14) : PaidStageStop x z := by
  obtain ⟨s,t,qs,pre,ring,tables,trace,off,ending⟩ :=
    launch_owner_timed_stop launch ready (startupBanksOfPaid x).2
  change Prefix image x.h ownerStop u z 359 at tail
  have same := prefix_end_eq tail pre
  subst s
  rcases ending with typed | ⟨pc,base,frame,_,_⟩
  · obtain ⟨v,_,path,dry,_,issued,_⟩ := packed x.h t typed
    have tape : TimedCalls x.h image z v qs := by
      simpa only [List.append_nil] using trace.trans (TimedCalls.of_stopped path dry)
    exact ⟨v,qs,tape,off,.inr issued⟩
  · have scan : ScanAt x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i 14 x.old := by
      simpa only [last] using x.scan
    have actual : Ring extra x.old d x.p (2^25-(x.i+1)) (26-(14+1)) z := by
      simpa only [Paid.n,Paid.k,last] using ring
    obtain ⟨v,_,_,steps,rejected⟩ := owner_failure_handler_to_reject scan actual tables pc base frame
    have tape : TimedCalls x.h image z v qs := by
      simpa only [List.append_nil] using trace.trans (TimedCalls.of_steps steps)
    exact ⟨v,qs,tape,off,.inl rejected⟩

/-- Follow the three physical HT handoffs in order, with a supplied ending at each miss or Owner. -/
theorem a5_stage_chain_of {x : Paid} {d w : MachineState} (launch : Launch x d w)
    (end_ : ℕ → MachineState → Prop)
    (prepend : ∀ {l : Layer} {s t qs}, TimedCalls x.h image s t qs → heapAllowed x.p l qs →
      (∀ q ∈ qs, q ∉ Set.range (message x.entry)) →
      NormalizedPass x.h x.v x.p l →
      end_ (judgeIndex l - 1) t → end_ (judgeIndex l) s)
    (lower : ∀ {u s l y}, Entry x d w l y u s →
      (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc ≠ successPC l → end_ (judgeIndex l) s)
    (owner : ∀ {u z y}, nextReady x d w .ht0 y u →
      Prefix image x.h (PathWindow.nextStop .ht0) u z (revealSteps .ht0 + advanceCost .ht0) → end_ 0 z) :
    end_ 3 w := by
  obtain ⟨s,initial⟩ := entryOfIncoming (l := .ht2) (y := 0) (u := w) launch ⟨rfl,rfl⟩
  have initialState : s = w := initial.prior
  subst s
  by_cases hit2 : (evalWithAnswerFn x.h (run x.v .ht2 0 (baseAt x.p .ht2))).1.pc = successPC .ht2
  · obtain ⟨_,u2,z2,_,_,allowed2,body2,off2,tail2,ready2,_,_⟩ := a5_matched_handoff_aligned launch initial hit2
    have entry1 := ht1_entry_at_handoff ready2 tail2
    let y1 := readTarget (evalWithAnswerFn x.h (run x.v .ht2 0 (chosenAt x.p .ht2))).1
    apply prepend (l := .ht2) body2 allowed2 off2 hit2
    by_cases hit1 : (evalWithAnswerFn x.h (run x.v .ht1 y1 (baseAt x.p .ht1))).1.pc = successPC .ht1
    · obtain ⟨_,u1,z1,_,_,allowed1,body1,off1,tail1,ready1,_,_⟩ := a5_matched_handoff_aligned launch entry1 hit1
      have entry0 := ht0_entry_at_handoff ready1 tail1
      let y0 := readTarget (evalWithAnswerFn x.h (run x.v .ht1 y1 (chosenAt x.p .ht1))).1
      apply prepend (l := .ht1) body1 allowed1 off1 hit1
      by_cases hit0 : (evalWithAnswerFn x.h (run x.v .ht0 y0 (baseAt x.p .ht0))).1.pc = successPC .ht0
      · obtain ⟨_,u0,z0,_,_,allowed0,body0,off0,tail0,ready0,_,_⟩ := a5_matched_handoff_aligned launch entry0 hit0
        exact prepend (l := .ht0) body0 allowed0 off0 hit0 (owner ready0 tail0)
      · exact lower entry0 hit0
    · exact lower entry1 hit1
  · exact lower initial hit2

/-- Every branch from the actual HT2 launch reaches a scan-free last-level stop. -/
theorem a5_paid_stage_chain {x : Paid} {d w : MachineState} (launch : Launch x d w)
    (last : x.j = 14) : PaidStageStop x w :=
  a5_stage_chain_of launch (fun _ => PaidStageStop x)
    (fun body _ off _ => PaidStageStop.prepend body off)
    (fun entry miss => a5_lower_paid_reject launch entry last miss)
    (fun ready tail => a5_owner_paid_stop launch ready tail last)

#print axioms ht1_entry_at_handoff
#print axioms ht0_entry_at_handoff
#print axioms a5_lower_paid_reject
#print axioms a5_owner_paid_stop
#print axioms a5_stage_chain_of
#print axioms a5_paid_stage_chain

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
