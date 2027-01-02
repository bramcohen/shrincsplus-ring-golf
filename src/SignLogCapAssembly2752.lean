import SignLogCapScan2752
import SignLogCapSkip2752
import SignLogCapInstalled2752
import SignLogCapRows2752
import SignLogCapSubmission2752

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Images
open Alias29.U2752.Signer.Scan (TFixed atHash reply restoreCode)
open Alias29.U2752.Signer.Scan (Paying)
open Alias29.U2752.SignerLog.History (im)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s entry tree : MachineState} {i j : ℕ} {fs : History Place}
    {h : Hash} {mark : Mark}

theorem ScanAt.tail_classified (d : ScanAt entry tree h mark fs i j s)
    (back : CodeAt im 0x1220 restoreCode) :
    let a := h (SaltWire.index entry h i)
    ∃ n c t, Steps im (reply s a) n c t ∧ c ≤ 413 ∧
      ((Uniform2752.GiveUp.Phys.selectPhys mark fs a = none ∧ Cut (Ready entry tree h mark) (i+1) j t) ∨
       ∃ p, Uniform2752.GiveUp.Phys.selectPhys mark fs a = some p ∧ Paying s t i a p) := by
  let a := h (SaltWire.index entry h i)
  have small : DigestGate.ticks a ≤ 2 := by unfold DigestGate.ticks; split <;> decide
  obtain ⟨u,run,pc,f,mem⟩ := route d d.target a
  have bound := (f.regs .x26 (by decide)).trans d.bound
  have ix := (f.regs .x25 (by decide)).trans d.ix
  cases pick : Uniform2752.Digest.pick mark a with
  | none =>
    have atSkip : u.pc = 0x1364 := by rw [pc,DigestGate.nextPC,pick]; rfl
    have sk := skip_steps SignerLog.Scan.exit_at' atSkip d.live ix bound
    have rejected : Uniform2752.GiveUp.Phys.selectPhys mark fs a = none := by
      simp [Uniform2752.GiveUp.Phys.selectPhys, pick]
    exact ⟨_,_,_,run.trans sk,by omega,.inl ⟨rejected,d.direct f⟩⟩
  | some p =>
    have atJump : u.pc = 0x1360 := by rw [pc,DigestGate.nextPC,pick]; rfl
    obtain ⟨_,_,v,check,_,cap,out⟩ :=
      history d d.both.bitmap d.carry.saved.limits d.both.log pick
        (t := u.setPC 0x1378) rfl (f.setPC _) (fun x => mem x)
    have path := (run.trans (SignerLog.Scan.jump' atJump)).trans check
    rcases out with ⟨rejected,vp,adv⟩|⟨sel,pay⟩
    · have live := d.live
      have sk := restore_steps SignerLog.Scan.exit_at' back vp (i := i+1)
        (by unfold Active at live; omega) live.1 adv.counter
        ((adv.keep .x26 (by decide)).trans d.bound)
      exact ⟨_,_,_,path.trans sk,by omega,.inl ⟨rejected,d.marked adv⟩⟩
    · exact ⟨_,_,v,path,by omega,.inr ⟨p,sel,pay⟩⟩

theorem ScanAt.tail (d : ScanAt entry tree h mark fs i j s)
    (back : CodeAt im 0x1220 restoreCode) :
    ∃ n c t, Steps im (reply s (h (SaltWire.index entry h i))) n c t ∧ c ≤ 413 ∧
      (Cut (Ready entry tree h mark) (i+1) j t ∨ Pay entry tree h mark i j t) := by
  obtain ⟨n,c,t,run,fee,skip | ⟨p,sel,pay⟩⟩ := d.tail_classified back
  · exact ⟨n,c,t,run,fee,.inl skip.2⟩
  · exact ⟨n,c,t,run,fee,.inr ⟨fs,s,p,d,sel,pay⟩⟩

#print axioms ScanAt.tail_classified

theorem scan (back : CodeAt im 0x1220 restoreCode) (r : Ready entry tree h mark i j s) :
    FixedSegment im h (fun t => Cut (Ready entry tree h mark) (i+1) j t ∨
      Pay entry tree h mark i j t) s 1 425 := by
  obtain ⟨fs,d⟩ := r
  obtain ⟨_,c,_,tail,le,out⟩ := d.tail back
  obtain ⟨prep,at',one,_⟩ := call d
  have hq : TFixed im h (fun t => Cut (Ready entry tree h mark) (i+1) j t ∨
      Pay entry tree h mark i j t) (atHash s) [SaltWire.index entry h i]
      ((SaltWire.index entry h i).blocks + 0) (c+0) :=
    .hash at' (.steps tail (.next out))
  rw [one] at hq
  exact (FixedSegment.steps prep hq.toFixed).weaken (by decide) (by omega)
end

section
open SignerLog (sub image)
open Uniform2752.Digest (Mark)
def Assembly (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  let entry := initialState sub .sign x
  ∃ (tree : MachineState) (mark : Mark),
    FixedSegment image h (Ready entry tree h mark 0 0) entry 609052 4289040586 ∧
    ∀ i j t, Pay entry tree h mark i j t →
      Rows image h (Cut (Ready entry tree h mark) (i+1) (j+1)) t

theorem Assembly.local_run {h : Hash} {x : ShrincsGolf.Input sub.sizes .sign}
    (a : Assembly h x) (w : Windows image) : Local sub h x := by
  obtain ⟨tree,mark,start,rows⟩ := a
  exact local_of_rows (s := sub) (x := x)
    (ready := Ready (initialState sub .sign x) tree h mark)
    (pay := Pay (initialState sub .sign x) tree h mark)
    start (fun _ _ _ r => Ready.active r) (fun _ _ _ p => Pay.active p)
    (fun _ _ _ r => scan w.back r) rows (reject w.exit h)

theorem assembled {A : Type} (key : KeyEvidence images2752 A)
    (sign : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Assembly h x) : sub.Termination :=
  evidence_termination key fun h x => (sign h x).local_run installed
end

end Alias29.U2752.LogCap
