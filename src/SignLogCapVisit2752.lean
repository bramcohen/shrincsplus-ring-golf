import SignLogCapScan2752
import SignLogCapSkip2752

/-! See docs/reduction/SignLogCapVisit2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Images
open Alias29.U2752.Signer.Scan (TFixed atHash reply restoreCode)
open Alias29.U2752.SignerLog.History (im select')
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s entry tree : MachineState} {i j : ℕ} {fs : History Place}
    {h : Hash} {mark : Mark}

theorem ScanAt.tail_with_skip (d : ScanAt entry tree h mark fs i j s)
    (back : CodeAt im 0x1220 restoreCode) :
    ∃ n c t, Steps im (reply s (h (SaltWire.index entry h i))) n c t ∧ c ≤ 413 ∧
      (Cut (Ready entry tree h mark) (i+1) j t ∨ Pay entry tree h mark i j t) ∧
      (select' mark fs (h (SaltWire.index entry h i)) = none → Cut (Ready entry tree h mark) (i+1) j t) := by
  let a := h (SaltWire.index entry h i)
  have small : DigestGate.ticks a ≤ 2 := by unfold DigestGate.ticks; split <;> decide
  obtain ⟨u,run,pc,f,mem⟩ := route d d.target a
  have bound := (f.regs .x26 (by decide)).trans d.bound
  have ix := (f.regs .x25 (by decide)).trans d.ix
  cases pick : Uniform2752.Digest.pick mark a with
  | none =>
    have atSkip : u.pc = 0x1364 := by rw [pc,DigestGate.nextPC,pick]; rfl
    have sk := skip_steps SignerLog.Scan.exit_at' atSkip d.live ix bound
    exact ⟨_, _, _, run.trans sk, by omega, .inl (d.direct f), fun _ => d.direct f⟩
  | some p =>
    have atJump : u.pc = 0x1360 := by rw [pc,DigestGate.nextPC,pick]; rfl
    obtain ⟨_,_,v,check,_,cap,out⟩ :=
      history d d.both.bitmap d.carry.saved.limits d.both.log pick
        (t := u.setPC 0x1378) rfl (f.setPC _) (fun x => mem x)
    have path := (run.trans (SignerLog.Scan.jump' atJump)).trans check
    rcases out with ⟨_,vp,adv⟩|⟨sel,pay⟩
    · have live := d.live
      have sk := restore_steps SignerLog.Scan.exit_at' back vp (i := i+1)
        (by unfold Active at live; omega) live.1 adv.counter
        ((adv.keep .x26 (by decide)).trans d.bound)
      exact ⟨_, _, _, path.trans sk, by omega, .inl (d.marked adv), fun _ => d.marked adv⟩
    · exact ⟨_, _, v, path, by omega, .inr ⟨fs, s, p, d, sel, pay⟩, fun no => by rw [no] at sel; cases sel⟩

theorem ScanAt.tail (d : ScanAt entry tree h mark fs i j s)
    (back : CodeAt im 0x1220 restoreCode) :
    ∃ n c t, Steps im (reply s (h (SaltWire.index entry h i))) n c t ∧ c ≤ 413 ∧
      (Cut (Ready entry tree h mark) (i+1) j t ∨ Pay entry tree h mark i j t) := by
  obtain ⟨n, c, t, run, bound, out, _⟩ := d.tail_with_skip back
  exact ⟨n, c, t, run, bound, out⟩

/-- A skipped scan and its ordinary continuation issue exactly the current scan query. -/
theorem ScanAt.skip_trace (d : ScanAt entry tree h mark fs i j s)
    (back : CodeAt im 0x1220 restoreCode)
    (skip : select' mark fs (h (SaltWire.index entry h i)) = none) :
    TFixed im h (Cut (Ready entry tree h mark) (i + 1) j) s [SaltWire.index entry h i] 1 425 := by
  obtain ⟨_, c, _, tail, bound, _, cut⟩ := d.tail_with_skip back
  obtain ⟨prep, at', one, _⟩ := call d
  have query : TFixed im h (Cut (Ready entry tree h mark) (i + 1) j) (atHash s)
      [SaltWire.index entry h i] ((SaltWire.index entry h i).blocks + 0) (c + 0) :=
    .hash at' (.steps tail (.next (cut skip)))
  rw [one] at query
  exact (TFixed.steps prep query).weaken (by decide) (by omega)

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

#print axioms ScanAt.tail_with_skip
#print axioms ScanAt.tail
#print axioms ScanAt.skip_trace
#print axioms scan
end Alias29.U2752.LogCap
