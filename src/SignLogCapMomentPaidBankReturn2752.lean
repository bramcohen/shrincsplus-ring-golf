import SignLogCapMomentPaidBankHandler2752
import SignLogRetainedBankSteps2752

/-! Physical paid traces to the next retained scan or a terminal branch.
See docs/reduction/SharedPaidBankFailure2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.LogCap (installed)
open Alias29.U2752.Signer.Scan.Attached (revealSteps advanceCost)
open Uniform2754.Calls.Digest (width)
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.SignSheet15 (widthBlocks)
open Alias29.U2752.LogCap.Price (TimedCalls listBlocks)
open Uniform2754.Calls.Digest (Stage)
open Issue (observe Prefix ownerStop)
open Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

def PaidBankReturn (x : Paid) (s : MachineState) : Prop :=
  ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
    (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
    (issued t = true ∨ t.pc = 0x136c ∨
      ∃ f : Stage, ScanKept x.entry x.tree x.h (Signer.TopTokens.mark x.roots)
        ((x.p,f)::x.fs) (x.i+1) (x.j+1) t ∧ VisitedQueries x.p (failureRow f) 3 qs ∧ PassedRange x.h x.v x.p (failureRow f) 3)

theorem PaidFailure.finish {x : Paid} {f : Stage} {s : MachineState}
    (failed : PaidFailure x f s) (bank : BankFrom x.tree x.old) :
    ∃ t, TimedCalls x.h image s t [] ∧
      ((¬ LogCap.Active (x.i+1) (x.j+1) ∧ t.pc = 0x136c) ∨
        ScanKept x.entry x.tree x.h (Signer.TopTokens.mark x.roots)
          ((x.p,f)::x.fs) (x.i+1) (x.j+1) t) := by
  obtain ⟨v,_,_,steps,_,result⟩ := LogCap.KeptSteps.failure_native installed
    (bank.move failed.bank.kept) failed.site failed.base x.scan.live x.scan.order failed.ix
    failed.paid x.scan.length failed.both failed.carry
  refine ⟨v,TimedCalls.of_steps steps,?_⟩
  by_cases live : LogCap.Active (x.i+1) (x.j+1)
  · rw [if_pos live] at result
    exact .inr result
  · rw [if_neg live] at result
    exact .inl ⟨live,result⟩

theorem a5_paid_bank_return {x : Paid} {d w : MachineState} (launch : Launch x d w)
    (bank : BankFrom x.tree x.old) : PaidBankReturn x w := by
  obtain ⟨t,qs,tape,off,ending⟩ := a5_paid_handlers launch
  rcases ending with ⟨success,_⟩ | ⟨f,failed,_,visits,passes⟩
  · exact ⟨t,qs,tape,off,.inl success⟩
  · obtain ⟨v,steps,result⟩ := failed.finish bank
    have trace : TimedCalls x.h image w v qs := by
      simpa only [List.append_nil] using tape.trans steps
    refine ⟨v,qs,trace,off,.inr ?_⟩
    rcases result with ⟨_,reject⟩ | kept
    · exact .inl reject
    · exact .inr ⟨f,kept,visits,passes⟩

theorem a5_owner_priced_cut {x : Paid} {d w u z : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u)
    (tail : Prefix image x.h (PathWindow.nextStop .ht0) u z (revealSteps .ht0 + advanceCost .ht0))
    (bank : BankFrom x.tree x.old) :
    ∃ t qs, TimedCalls x.h image z t qs ∧ (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      listBlocks qs + 97 ≤ widthBlocks (widthIndex (width x.p)) + 1250000 ∧
      (Typed t ∨ LogCap.Cut (LogCap.Ready x.entry x.tree x.h (Signer.TopTokens.mark x.roots))
        (x.i+1) (x.j+1) t) := by
  obtain ⟨s,t,qs,pre,ring,tables,ringBank,tape,allowed,cost,ending⟩ :=
    launch_owner_priced_stop launch ready (startupBanksOfPaid x).2
  change Prefix image x.h ownerStop u z 359 at tail
  have same := prefix_end_eq tail pre
  subst s
  rcases ending with typed|⟨pc,base,fr,counts,kept⟩
  · exact ⟨t,qs,tape,allowed,cost,.inl typed⟩
  · have miss := PaidFailure.ofOwnerReturn ring tables ringBank pc base fr counts kept
    obtain ⟨v,dry,stop⟩ := miss.finish bank
    have whole : TimedCalls x.h image z v qs := by
      simpa only [List.append_nil] using tape.trans dry
    refine ⟨v,qs,whole,allowed,cost,.inr ?_⟩
    rcases stop with reject|ready
    · exact .inr reject
    · exact .inl ⟨_,ready.1⟩

#print axioms a5_owner_priced_cut

#print axioms PaidFailure.finish
#print axioms a5_paid_bank_return

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
