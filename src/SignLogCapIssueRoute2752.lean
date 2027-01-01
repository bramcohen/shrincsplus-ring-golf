import SignLogCapScan2752
import SignLogCapSkip2752
import SignLogPaid2752
import IssuedPaths

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Images
open Alias29.U2752.LogCap
open Alias29.U2752.Signer.Scan (TFixed atHash reply Paying)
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
theorem dispatch (d : ScanAt entry tree h mark fs i j s) :
    let a := h (SaltWire.index entry h i)
    ∃ n c t, Steps im (reply s a) n c t ∧ c ≤ 413 ∧
      (Cut (Ready entry tree h mark) (i+1) j t ∨
        ∃ p, selectPhys mark fs a = some p ∧ Paying s t i a p) := by
  intro a
  have small : DigestGate.ticks a ≤ 2 := by unfold DigestGate.ticks; split <;> decide
  obtain ⟨u,run,pc,f,mem⟩ := route d d.target a
  have bound := (f.regs .x26 (by decide)).trans d.bound
  have ix := (f.regs .x25 (by decide)).trans d.ix
  cases pick : Uniform2752.Digest.pick mark a with
  | none =>
    have atSkip : u.pc = 0x1364 := by rw [pc,DigestGate.nextPC,pick]; rfl
    have sk := skip_steps Scan.exit_at' atSkip d.live ix bound
    exact ⟨_,_,_,run.trans sk,by omega,.inl (d.direct f)⟩
  | some p =>
    have atJump : u.pc = 0x1360 := by rw [pc,DigestGate.nextPC,pick]; rfl
    obtain ⟨_,_,v,check,_,cap,out⟩ :=
      LogCap.history d d.both.bitmap d.carry.saved.limits d.both.log pick
        (t := u.setPC 0x1378) rfl (f.setPC _) (fun x => mem x)
    have path := (run.trans (Scan.jump' atJump)).trans check
    rcases out with ⟨_,vp,adv⟩|⟨sel,pay⟩
    · have live := d.live
      have sk := restore_steps Scan.exit_at' Scan.restore_at' vp (i := i+1)
        (by unfold Active at live; omega) live.1 adv.counter
        ((adv.keep .x26 (by decide)).trans d.bound)
      exact ⟨_,_,_,path.trans sk,by omega,.inl (d.marked adv)⟩
    · exact ⟨_,_,v,path,by omega,.inr ⟨p,sel,pay⟩⟩

/-- A skipped scan reaches the same payment level using at most its scan block. -/
theorem scan_skip (d : ScanAt entry tree h mark fs i j s)
    (skip : Uniform2752.PhysSelect.kind mark fs (h (SaltWire.index entry h i)) = .skip) :
    FixedSegment im h (Cut (Ready entry tree h mark) (i + 1) j) s 1 425 := by
  let a := h (SaltWire.index entry h i)
  have noPay : selectPhys mark fs a = none := by
    cases chosen : selectPhys mark fs a with
    | none => rfl
    | some p =>
      obtain ⟨pick, allowed⟩ := Uniform2752.GiveUp.Phys.selectPhys_some chosen
      change Uniform2752.PhysSelect.kind mark fs a = .skip at skip
      cases stratum : Uniform2752.PhysSelect.stratum fs p <;>
        simp [Uniform2752.PhysSelect.kind, Uniform2752.PhysSelect.kindOf, pick, allowed,
          stratum] at skip
  obtain ⟨_, c, _, tail, bound, out⟩ := dispatch d
  have cut := out.resolve_right fun ⟨p, chosen, _⟩ => by
    have selected : selectPhys mark fs a = some p := chosen
    rw [noPay] at selected
    cases selected
  obtain ⟨prep, atQuery, one, _⟩ := LogCap.call d
  have scan : TFixed im h (Cut (Ready entry tree h mark) (i + 1) j) (atHash s)
      [SaltWire.index entry h i] ((SaltWire.index entry h i).blocks + 0) (c + 0) :=
    .hash atQuery (.steps tail (.next cut))
  rw [one] at scan
  exact (FixedSegment.steps prep scan.toFixed).weaken (by decide) (by omega)

theorem rejectPath {post : MachineState → Prop} (pc : s.pc = 0x136c) :
    Issued.Path h im True post s := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch im s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at Scan.exit_at' 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch im u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at Scan.exit_at' 4 _ rfl u up).trans rfl
  have endpc : (Signer.Scan.halt s).pc = 0x1374 := congrArg (· + 4) up
  have last : fetch im (Signer.Scan.halt s) = some (.base .ECALL) :=
    (CodeAt.fetch_at Scan.exit_at' 5 _ rfl _ endpc).trans rfl
  have run : Steps im s 2 2 (Signer.Scan.halt s) := .step first rfl (.step second rfl (.refl _))
  exact .steps run (.stop trivial last rfl (fun _ => by change (1 : Word) ≠ 0; decide))

#print axioms scan_skip
end Alias29.U2752.SignerLog.CapIssue
