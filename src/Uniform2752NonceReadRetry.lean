import Uniform2752NonceReadScan

/-! Strengthen R9aPaymentDispatch2752 by preserving a recurring query.
See NonceRun2752.md. -/
namespace Alias29.U2752.LogCap
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (TopBank BankFrame ScanB)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both FailureAt' SavedFor failedStage)
open SignerLog.CapIssue (Arrived)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (recurs throughSteps)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

variable {q : Query}

def withRead (s : MachineState) (h : Hash) (q : Query) (C : MachineState → Prop) : Prop :=
  ∃ e, Arrived s h e ∧ C e ∧ recurs SignerLog.image h q e

theorem retryRead {ready : Index} (w : Windows SignerLog.image) (d : AfterWrite ready i j s)
    (read : recurs SignerLog.image h q s) : withRead s h q (Cut ready i j) := by
  by_cases more : j < 15
  · have first := slot_more w.slots d.pc d.base (by rw [d.paid]; exact more)
    have run := first.trans (resume_steps w rfl d.base d.hi more d.ix d.paid)
    exact ⟨_,.steps run (.next rfl),guard_cut d.ok,throughSteps run read⟩
  · have last : (retryTarget s).pc = 0x136c := if_neg (by rw [d.paid]; omega)
    have off : ¬ Active i j := fun a => more a.1
    have run := slot_steps w.slots d.pc d.base
    exact ⟨_,.steps run (.next rfl),.inr ⟨off,last⟩,throughSteps run read⟩

#print axioms retryRead

theorem failureRead {f : Stage}
    (w : Windows SignerLog.image) (bank : TopBank s) (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s)
    (read : recurs SignerLog.image h q s) :
    withRead s h q (Cut (ScanB entry tree h mark ((p,f)::fs)) (i+1) (j+1)) := by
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
  have a : AfterWrite (ScanB entry tree h mark ((p,f)::fs)) (i+1) (j+1) t :=
    ⟨pc,sp,by unfold Active at live; omega,ix',paid',
      fun act => ScanB.reenter (banks.top bank) (restored_scan sp ix' paid' act (Nat.succ_le_succ order)
        (congrArg Nat.succ len) ok data)⟩
  obtain ⟨e,arr,cut,late⟩ := retryRead w a (throughSteps run read)
  exact ⟨e,.steps run arr,cut,late⟩

/-- zeroCut: a zero status at the caller reaches the cut. -/
theorem Back.zeroRead {r : Row} (d : Back entry tree h mark fs i j p r s)
    (w : Windows SignerLog.image) (bank : TopBank s) (zero : s.getReg .x10 = 0)
    (read : recurs SignerLog.image h q s) :
    withRead s h q (Cut (ScanB entry tree h mark ((p,failedStage r)::fs)) (i+1) (j+1)) := by
  obtain ⟨t,run,pc,sp,mem⟩ := caller_zero r s d.pc zero
  have save : SavedFor t p (failedStage r) := by
    have a := d.saved
    cases r <;> simp only [failedStage,SavedFor,mem] <;> exact a
  have point : t.pc = SignerLog.Scan.failurePC (failedStage r) :=
    pc.trans (by cases r <;> rfl)
  have kept : TopBank t := bank.move (.of_frame (fun q _ => mem q))
  obtain ⟨e,arr,cut,late⟩ := failureRead w kept ⟨point,save⟩ (sp.trans d.base) d.live d.order
    ((mem _).trans d.ix) (by rw [mem,d.paid]) d.len (d.both.frame fun x _ => mem x)
    (d.carry.transfer fun x _ => mem x) (throughSteps run read)
  exact ⟨e,.steps run arr,cut,late⟩

#print axioms failureRead
#print axioms Back.zeroRead
end Alias29.U2752.LogCap
