import SignLogCapIssueRoute2752
import SignLogRetainedSearch2752
import SignLogCapSkip2752
import SignLogPaid2752
import IssuedPaths

/-! See SignLogRetainedIssue2752.md and SignLogRecordedScan2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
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

open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept BankFrom BankFrame)

def KeptReady (entry tree : MachineState) (h : Hash) (mark : Mark) : Index :=
  fun i j s => ∃ fs, ScanKept entry tree h mark fs i j s

variable {entry tree s : MachineState} {i j : ℕ} {fs : Uniform2752.Loop.History Place}
    {h : Hash} {mark : Mark}

/-- Preserve the origin of a payment, including the actual post-answer route. -/
theorem dispatchRecorded (scan : ScanKept entry tree h mark fs i j s) :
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
    refine ⟨_,_,_,run.trans sk,by omega,.inl ⟨by rw [selectPhys,pick] <;> rfl,?_⟩⟩
    by_cases active : Active (i+1) j
    · exact .inl (KeptSteps.direct_exact scan f active)
    · exact .inr ((d.direct f).resolve_left (fun live => active live.active))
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
      by_cases active : Active (i+1) j
      · exact .inl (KeptSteps.marked_exact scan adv active)
      · exact .inr ((d.marked adv).resolve_left (fun live => active live.active))
    · exact ⟨_,_,v,path,by omega,.inr ⟨p,sel,pay⟩⟩


theorem dispatchKept (scan : ScanKept entry tree h mark fs i j s) :
    let a := h (SaltWire.index entry h i)
    ∃ n c t, Steps im (reply s a) n c t ∧ c ≤ 413 ∧
      (Cut (KeptReady entry tree h mark) (i+1) j t ∨
        ∃ p, selectPhys mark fs a = some p ∧ Paying s t i a p) := by
  intro a
  obtain ⟨n,c,t,step,cap,out⟩ := dispatchRecorded scan
  refine ⟨n,c,t,step,cap,?_⟩
  rcases out with ⟨_,live | stop⟩ | pay
  · exact .inl (.inl ⟨fs,live⟩)
  · exact .inl (.inr stop)
  · exact .inr pay

#print axioms dispatchRecorded
#print axioms dispatchKept
open SignerLog.Scan (Both FailureAt')
open Uniform2754.Calls.Digest (Stage)
variable {p : Place} {f : Stage} {t : MachineState}

private theorem retryPost {ready : Index} {P : MachineState → Prop} (w : Windows im)
    (d : AfterWrite ready i j s) (next : ready i j (reenter s) → P (reenter s)) :
    Issued.Path h im True P s := by
  by_cases more : j < 15
  · have first := slot_more w.slots d.pc d.base (by rw [d.paid]; exact more)
    have run := first.trans (resume_steps w rfl d.base d.hi more d.ix d.paid)
    refine .steps run ?_
    by_cases active : Active i j
    · rw [guardPC,if_pos active]
      exact .next (next (d.ok active))
    · apply rejectPath
      change guardPC i j = 0x136c
      rw [guardPC,if_neg active]
  · have last : (retryTarget s).pc = 0x136c := if_neg (by have := d.paid; omega)
    exact .steps (slot_steps w.slots d.pc d.base) (rejectPath last)

theorem retryKept (w : Windows im) (bank : BankFrom tree s)
    (d : AfterWrite (Ready entry tree h mark) i j s) :
    Issued.Path h im True (KeptReady entry tree h mark i j) s := by
  apply retryPost w d
  rintro ⟨xs,ready⟩
  exact ⟨xs,ScanKept.reenter bank ready⟩

theorem refusalRecorded (w : Windows im) (bank : BankFrom tree t)
    (d : ScanAt entry tree h mark fs i j s) (site : FailureAt' t p f)
    (base : t.getReg .x2 = 0x18d0) (ix : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1))
    (paid : (t.getMem 0x18d8).toNat = j+1) (both : Both fs t)
    (carry : Carry entry tree h mark t) :
    Issued.Path h im True (ScanKept entry tree h mark ((p,f)::fs) (i+1) (j+1)) t := by
  have live := d.live
  unfold Active at live
  obtain ⟨_,_,v,run,pc,sp,data,mem⟩ := Scan.write site base both (by have := d.length; omega)
  have frame : BankFrame t v := by
    intro q lo _
    apply mem
    intro bad
    have := history_band bad
    omega
  have counter : v.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  have count : (v.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  have after : AfterWrite (ScanAt entry tree h mark ((p,f)::fs)) (i+1) (j+1) v :=
    ⟨pc,sp,by omega,counter,count,fun active =>
      restored_scan sp counter count active (Nat.succ_le_succ d.order)
        (congrArg Nat.succ d.length) data (carry.transfer fun x hx => mem x hx.safe)⟩
  exact .steps run (retryPost w after (ScanKept.reenter (bank.extend frame)))

theorem refusalKept (w : Windows im) (bank : BankFrom tree t)
    (d : ScanAt entry tree h mark fs i j s) (site : FailureAt' t p f)
    (base : t.getReg .x2 = 0x18d0) (ix : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1))
    (paid : (t.getMem 0x18d8).toNat = j+1) (both : Both fs t)
    (carry : Carry entry tree h mark t) :
    Issued.Path h im True (KeptReady entry tree h mark (i+1) (j+1)) t := by
  exact (refusalRecorded w bank d site base ix paid both carry).bind
    fun _ next => .next ⟨(p,f)::fs,next⟩

#print axioms retryPost
#print axioms refusalRecorded
#print axioms retryKept
#print axioms refusalKept
end Alias29.U2752.SignerLog.CapIssue
