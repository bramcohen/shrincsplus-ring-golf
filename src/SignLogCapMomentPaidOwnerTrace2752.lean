import SignLogA5PairedBody2752
import SignLogCapMomentPaidHTBodyTrace2752

/-! The permitted physical Owner trace through the paired budget.
See docs/reduction/SharedPaidOwnerPhysicalTrace2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.LogCap (HasCounts permitted_off_message)
open Alias29.U2752.LogCap.Price (TimedCalls)
open Alias29.U2752.Retained (Kept)
open Alias29.U2752.Signer.Scan.Attached.Route (Ring height)
open Alias29.U2752.Signer.Scan (retryExtra)
open Issue (Prefix ownerStop)
open Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

/-- The fixed block price is carried by the same tape that reaches the first seek. -/
theorem Front.owner_fixed_timed {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (front : Front x d w y u s a b) :
    ∃ qs : List Query, TimedCalls x.h image s a qs ∧
      (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      (qs.map Query.blocks).sum = Alias29.U2752.Signer.Scan.RingRows.price (height x.p).value.toNat 44 := by
  obtain ⟨i,receipt,_⟩ := front.fixedTape
  obtain ⟨path,qs,trace,allowed,blocks⟩ := receipt
  exact ⟨qs,TimedCalls.of_stopped path trace,allowed,blocks⟩

/-- Preserve the physical query list and its exact endpoint through both outcomes. -/
theorem Front.owner_timed_stop {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (front : Front x d w y u s a b)
    (tail : pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)) :
    ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
      (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨v,_,_,_,⟨actual,qs,requests,allowed⟩,_,result⟩ := front.prependBudget tail
  have trace := TimedCalls.of_stopped actual requests
  rcases result with ⟨typed,_,_,_⟩ | ⟨k,_,retry,_,stack,frame,count,kept,_,_⟩
  · exact ⟨v,qs,trace,allowed,.inl typed⟩
  · obtain ⟨t,path,dry,pc,base,after,lastCount,lastKept⟩ := ownerCutKept x.h v k retry
    have timed : TimedCalls x.h image s t qs := by
      simpa only [List.append_nil] using trace.trans (TimedCalls.of_stopped path dry)
    exact ⟨t,qs,timed,allowed,.inr ⟨pc,base.trans stack,frame.trans after,
      countTrans s v t count lastCount,kept.trans lastKept⟩⟩

/-- Keep the frame from the actual scan to the physical Owner ring. -/
theorem launch_owner_timed_stop_kept {x : Paid} {d w u : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v) :
    ∃ (s t : MachineState) (qs : List Query), Prefix image x.h ownerStop u s 359 ∧
      Ring retryExtra x.old d x.p x.n x.k s ∧ HasCounts s ∧ BankFrom x.old s ∧
      TimedCalls x.h image s t qs ∧ (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨s,a,b,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,qs,timed,allowed,out⟩ := front.owner_timed_stop (Live.pairedSeeks front rows launch init)
  exact ⟨s,t,qs,front.pre,front.ring,front.table,front.topBank,timed,allowed,out⟩

theorem launch_owner_timed_stop {x : Paid} {d w u : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v) :
    ∃ (s t : MachineState) (qs : List Query), Prefix image x.h ownerStop u s 359 ∧
      Ring retryExtra x.old d x.p x.n x.k s ∧ HasCounts s ∧
      TimedCalls x.h image s t qs ∧ (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨s,t,qs,pre,ring,table,_,trace,allowed,ending⟩ := launch_owner_timed_stop_kept launch ready init
  exact ⟨s,t,qs,pre,ring,table,trace,
    fun q hq => permitted_off_message (allowed q hq) x.entry,ending⟩

#print axioms Front.owner_timed_stop
#print axioms launch_owner_timed_stop_kept
#print axioms launch_owner_timed_stop

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
