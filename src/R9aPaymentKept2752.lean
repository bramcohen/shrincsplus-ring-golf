import SignLogRetainedBankSelected2752
import R9aPaymentBoot2752
import SignLogBankSteps2752
import SignLogCapIssueExits2752
import ReaderWriterRoute2752

/-! Keep the bank at each concrete scan cut.
See docs/reduction/ReaderPaidProducer2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (BankFrom BankFrame ScanKept)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Images
open Alias29.U2752.LogCap
open Alias29.U2752.Signer.Scan (atHash reply Paying)
open Alias29.U2752.SignerLog.History (im)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s : MachineState} {i j : ℕ} {fs : Uniform2752.Loop.History Place}
    {h : Hash} {mark : Mark}

/-- Preserve the origin of a payment, including the actual post-answer route. -/
theorem dispatch_kept_exact (scan : ScanKept entry tree h mark fs i j s) :
    let a := h (SaltWire.index entry h i)
    ∃ n c t, Steps im (reply s a) n c t ∧ c ≤ 413 ∧
      ((selectPhys mark fs a = none ∧ Cut (ScanKept entry tree h mark fs) (i+1) j t) ∨
        ∃ p, selectPhys mark fs a = some p ∧ Paying s t i a p) := by
  intro a
  have d := scan.1
  have small : DigestGate.ticks a ≤ 2 := by unfold DigestGate.ticks; split <;> decide
  obtain ⟨u,run,pc,f,mem⟩ := route d d.target a
  have bound := (f.regs .x26 (by decide)).trans d.bound
  have ix := (f.regs .x25 (by decide)).trans d.ix
  cases pick : Uniform2752.Digest.pick mark a with
  | none =>
    have atSkip : u.pc = 0x1364 := by rw [pc,DigestGate.nextPC,pick]; rfl
    have sk := skip_steps Scan.exit_at' atSkip d.live ix bound
    refine ⟨_,_,_,run.trans sk,by omega,.inl ⟨by rw [selectPhys,pick]; rfl,?_⟩⟩
    by_cases live : Active (i+1) j
    · exact .inl (KeptSteps.direct_exact scan f live)
    · exact .inr ⟨live,by change guardPC (i+1) j = 0x136c; exact if_neg live⟩
  | some p =>
    have atJump : u.pc = 0x1360 := by rw [pc,DigestGate.nextPC,pick]; rfl
    obtain ⟨_,_,v,check,_,cap,out⟩ :=
      LogCap.history d d.both.bitmap d.carry.saved.limits d.both.log pick
        (t := u.setPC 0x1378) rfl (f.setPC _) (fun x => mem x)
    have path := (run.trans (Scan.jump' atJump)).trans check
    rcases out with ⟨miss,vp,adv⟩|⟨sel,pay⟩
    · have live := d.live
      have sk := restore_steps Scan.exit_at' Scan.restore_at' vp (i := i+1)
        (by unfold Active at live; omega) live.1 adv.counter
        ((adv.keep .x26 (by decide)).trans d.bound)
      refine ⟨_,_,_,path.trans sk,by omega,.inl ⟨miss,?_⟩⟩
      by_cases next : Active (i+1) j
      · exact .inl (KeptSteps.marked_exact scan adv next)
      · exact .inr ⟨next,by change guardPC (i+1) j = 0x136c; exact if_neg next⟩
    · exact ⟨_,_,v,path,by omega,.inr ⟨p,sel,pay⟩⟩


#print axioms dispatch_kept_exact
end Alias29.U2752.SignerLog.CapIssue

namespace Alias29.U2752.LogCap
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (BankFrom BankFrame ScanKept)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both FailureAt' SavedFor failedStage)
open SignerLog.CapIssue (Reaches)
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

/-- logCut: the failure log reaches the cut at the incremented counters. -/
theorem failure_kept_steps {f : Stage}
    (w : Windows SignerLog.image) (bank : BankFrom tree s) (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    ∃ t n c, Steps SignerLog.image s n c t ∧
      Cut (ScanKept entry tree h mark ((p,f)::fs)) (i+1) (j+1) t := by
  obtain ⟨k,cap,t,run,pc,sp,ok,mem⟩ :=
    SignerLog.Scan.write site base both (by have := live.1; omega)
  have ix' : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  have paid' : (t.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  have data : Carry entry tree h mark t := d.transfer fun x hx => mem x hx.safe
  have banks : BankFrame s t := by
    intro x lo _
    apply mem
    intro bad
    have := history_band bad
    omega
  have a : AfterWrite (ScanKept entry tree h mark ((p,f)::fs)) (i+1) (j+1) t :=
    ⟨pc,sp,by unfold Active at live; omega,ix',paid',
      fun act => ScanKept.reenter (bank.extend banks) (restored_scan sp ix' paid' act (Nat.succ_le_succ order)
        (congrArg Nat.succ len) ok data)⟩
  obtain ⟨e,_,_,tail,cut⟩ := SignerLog.CapIssue.AfterWrite.steps w a
  exact ⟨e,_,_,run.trans tail,cut⟩

theorem failure_kept_exact {f : Stage}
    (w : Windows SignerLog.image) (bank : BankFrom tree s) (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    Reaches s h (Cut (ScanKept entry tree h mark ((p,f)::fs)) (i+1) (j+1)) := by
  obtain ⟨e,_,_,run,cut⟩ := failure_kept_steps w bank site base live order ix paid len both d
  exact ⟨e,.steps run (.next rfl),cut⟩

/-- zeroCut: a zero status at the caller reaches the cut. -/
theorem Back.zero_kept_steps {r : Row} (d : Back entry tree h mark fs i j p r s)
    (w : Windows SignerLog.image) (bank : BankFrom tree s) (zero : s.getReg .x10 = 0) :
    ∃ t n c, Steps SignerLog.image s n c t ∧
      Cut (ScanKept entry tree h mark ((p,failedStage r)::fs)) (i+1) (j+1) t := by
  obtain ⟨t,run,pc,sp,mem⟩ := caller_zero r s d.pc zero
  have save : SavedFor t p (failedStage r) := by
    have a := d.saved
    cases r <;> simp only [failedStage,SavedFor,mem] <;> exact a
  have point : t.pc = SignerLog.Scan.failurePC (failedStage r) :=
    pc.trans (by cases r <;> rfl)
  have kept : BankFrom tree t := bank.move (.of_frame (fun q _ => mem q))
  obtain ⟨e,_,_,tail,cut⟩ := failure_kept_steps w kept ⟨point,save⟩ (sp.trans d.base) d.live d.order
    ((mem _).trans d.ix) (by rw [mem,d.paid]) d.len (d.both.frame fun x _ => mem x)
    (d.carry.transfer fun x _ => mem x)
  exact ⟨e,_,_,run.trans tail,cut⟩

theorem Back.zero_kept_exact {r : Row} (d : Back entry tree h mark fs i j p r s)
    (w : Windows SignerLog.image) (bank : BankFrom tree s) (zero : s.getReg .x10 = 0) :
    Reaches s h (Cut (ScanKept entry tree h mark ((p,failedStage r)::fs)) (i+1) (j+1)) := by
  obtain ⟨e,_,_,run,cut⟩ := d.zero_kept_steps w bank zero
  exact ⟨e,.steps run (.next rfl),cut⟩

#print axioms failure_kept_steps
#print axioms Back.zero_kept_steps
#print axioms failure_kept_exact
#print axioms Back.zero_kept_exact
end Alias29.U2752.LogCap

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (sub image)
open SignerLog.Scan (ExitLink Succeeds stopped_link logInv_nil)
open SignerLog.Scan.TargetStages (startup Started OwnerStartup owner_startup)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

theorem BootProof.Returned.arrivedKept (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    let v := evalWithAnswerFn h (startup sk m)
    SignerLog.CapIssue.Arrived (tailEntry sk m) h v ∧
      ScanKept (tailEntry sk m) tree h (mark p) [] 0 0 v ∧
      Started sk m h v ∧ OwnerStartup sk m h := by
  dsimp only
  obtain ⟨arr,scan,start,front⟩ := ret.arrivedBank pair
  refine ⟨arr,⟨scan.1,?_⟩,start,front⟩
  obtain ⟨d,room,safe,span⟩ := ret.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  rw [startup_eq_first d.pc limit d.state d.counter d.paid]
  apply SignerLog.Scan.TargetStages.Retry.A5.BankFrom.move (s := (evalWithAnswerFn h (bothRun sk m)).1)
    ⟨(BootProof.banksAtBoot d.pc).1,ret.keptBoot⟩
  apply Alias29.U2752.Retained.Kept.of_frame
  intro q hq
  unfold Alias29.U2752.Retained.Bank at hq
  exact first_mem _ q (by omega)

#print axioms BootProof.Returned.arrivedKept
end Alias29.U2752.LogCap
