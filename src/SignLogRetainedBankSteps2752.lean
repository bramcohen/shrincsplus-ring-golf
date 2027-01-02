import SignLogBankSteps2752
import SignLogRetainedBankBase2752

namespace Alias29.U2752.LogCap.KeptSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Signer.Scan (FirstResume Frame Advanced restored)
open SignerLog.Scan (ExitLink Both logInv_nil FailureAt')
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept TopBank BankFrame BankFrom)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s t entry tree : MachineState} {i j : ℕ} {fs : History Place}
    {h : Hash} {mark : Mark} {a : BitVec 256}

theorem again_exact (d : ScanKept entry tree h mark fs i j s)
    (ix : t.getReg .x25 = BitVec.ofNat 64 (i+1))
    (frame : Frame s (t.setReg .x25 (s.getReg .x25))) :
    Active (i+1) j → ScanKept entry tree h mark fs (i+1) j (t.setPC (guardPC (i+1) j)) := by
  intro live
  obtain ⟨d,top⟩ := d
  rw [guardPC,if_pos live]
  have keep (x : Word) (hx : x.toNat < 4096 ∨ 4192 ≤ x.toNat) :
      (t.setPC 0x1238).getMem x = s.getMem x := by
    apply frame.mem
    refine ⟨?_,?_,hx.imp_left (fun _ => by omega)⟩ <;> rintro rfl <;> exact absurd hx (by decide)
  have banks : BankFrame s (t.setPC 0x1238) := fun q lo _ => keep q (.inr (by omega))
  refine ⟨?_,top.extend banks⟩
  have data : Carry entry tree h mark (t.setPC 0x1238) :=
    d.carry.transfer (fun x hx => keep x hx.away)
  have hd := frame.header d.header
  have aim := frame.ready d.target
  refine ⟨live,Nat.le.step d.order,rfl,
    ⟨hd.first,hd.m0,hd.m1,hd.m2,hd.m3,hd.pad⟩,
    (frame.regs .x8 (by decide)).trans d.lo,(frame.regs .x9 (by decide)).trans d.hi,
    ix,(frame.regs .x26 (by decide)).trans d.bound,?_,d.length,?_,
    ⟨aim.state,aim.lut,aim.period,aim.radix,aim.stride,aim.offset,aim.first,aim.second,
      data.table,data.tokens⟩,data⟩
  · rw [keep _ (by decide)]
    exact d.paid
  · exact d.both.frame fun x hx => keep x (.inr (by have := history_band hx; omega))

theorem direct_exact (d : ScanKept entry tree h mark fs i j s) (f : Frame s t) :
    Active (i+1) j → ScanKept entry tree h mark fs (i+1) j
      ((t.setReg .x25 (BitVec.ofNat 64 (i+1))).setPC (guardPC (i+1) j)) := by
  refine again_exact d (t := t.setReg .x25 (BitVec.ofNat 64 (i+1))) rfl ?_
  refine ⟨?_,f.mem⟩
  intro r hr
  by_cases e : r = .x25
  · subst r; rfl
  · refine Eq.trans ?_ (f.regs r hr)
    cases r <;> first | rfl | exact absurd rfl e

theorem marked_exact (d : ScanKept entry tree h mark fs i j s) (adv : Advanced s t i a) :
    Active (i+1) j → ScanKept entry tree h mark fs (i+1) j ((restored t).setPC (guardPC (i+1) j)) := by
  refine again_exact d (t := restored t) adv.counter ?_
  refine ⟨?_,adv.outside⟩
  intro r hr
  cases r <;> first | rfl | exact d.1.target.stride.symm | exact d.1.target.offset.symm |
    exact d.1.target.first.symm | (refine Eq.trans ?_ (adv.keep _ ?_); rfl; decide) |
    exact absurd hr (by decide)

theorem failure_native {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {f : Stage}
    (installed : Windows SignerLog.image) (bank : BankFrom tree s)
    (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    ∃ u n c, Steps SignerLog.image s n c u ∧ c ≤ 50 ∧
      if Active (i+1) (j+1) then ScanKept entry tree h mark ((p,f)::fs) (i+1) (j+1) u
      else u.pc = 0x136c := by
  obtain ⟨k,cap,t,run,pc,sp,ok,mem⟩ :=
    SignerLog.Scan.write site base both (by have := live.1; omega)
  have paid' : (t.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  by_cases room : j+1 < 15
  · have ix' : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
      (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
    have slots := slot_more installed.slots pc sp (by rw [paid']; exact room)
    have hi : i+1 ≤ 2^25 := by unfold Active at live; omega
    have resume := resume_steps installed (s := atResume t) rfl sp hi room ix' paid'
    by_cases more : Active (i+1) (j+1)
    · rw [guardPC,if_pos more] at resume
      refine ⟨reenter t,_,_,(run.trans slots).trans resume,by omega,?_⟩
      rw [if_pos more]
      have banks : BankFrame s t := by
        intro x lo _
        apply mem
        intro bad
        have := history_band bad
        omega
      have data : Carry entry tree h mark t := d.transfer fun x hx => mem x hx.safe
      apply SignerLog.Scan.TargetStages.Retry.A5.ScanKept.reenter (bank.extend banks)
      exact restored_scan sp ix' paid' more (Nat.succ_le_succ order) (congrArg Nat.succ len) ok data
    · let u := (restored (resumed (atResume t))).setPC (guardPC (i+1) (j+1))
      refine ⟨u,_,_,(run.trans slots).trans resume,by omega,?_⟩
      rw [if_neg more]
      change guardPC (i+1) (j+1) = 0x136c
      exact if_neg more
  · have more : ¬ Active (i+1) (j+1) := fun a => room a.1
    refine ⟨retryTarget t,_,_,run.trans (slot_steps installed.slots pc sp),by omega,?_⟩
    rw [if_neg more]
    change (if (t.getMem 0x18d8).toNat < 15 then 0x145c else 0x136c) = _
    rw [paid',if_neg room]

theorem failure_exact {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {f : Stage}
    (installed : Windows SignerLog.image) (bank : BankFrom tree s)
    (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    Active (i+1) (j+1) → ∃ u, ExitLink SignerLog.image h s u 50 ∧
      ScanKept entry tree h mark ((p,f)::fs) (i+1) (j+1) u := by
  intro more
  obtain ⟨u,_,_,steps,budget,end_⟩ :=
    failure_native installed bank site base live order ix paid len both d
  rw [if_pos more] at end_
  exact ⟨u,(ExitLink.steps (h := h) steps).weaken budget,end_⟩

#print axioms again_exact
#print axioms direct_exact
#print axioms marked_exact
#print axioms failure_native
#print axioms failure_exact
end Alias29.U2752.LogCap.KeptSteps
