import SignLogRetainedBankSelected2752
import SignLogA5Edge2752

/-! See SignLogRetainedBankFrom2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept TopBank SelectedKept)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.Images
open Signer.Scan (Paying reply)
open SignerLog.Scan (ExitLink)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys (selectPhys)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s entry tree : MachineState} {i j : ℕ} {fs : History Place}
    {h : Hash} {mark : Mark}

def EdgeKept (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (s : MachineState) (a : BitVec 256) : Prop :=
  (selectPhys mark fs a = none ∧
    (Active (i+1) j → ∃ t, ExitLink SignerLog.image h s t 471 ∧
      ScanKept entry tree h mark fs (i+1) j t)) ∨
  (∃ p t, selectPhys mark fs a = some p ∧ ExitLink SignerLog.image h s t 471 ∧ Paying s t i a p)

theorem edgeKept_with_skip_steps (scan : ScanKept entry tree h mark fs i j s) :
    EdgeKept entry tree h mark fs i j s (h (SaltWire.index entry h i)) ∧
    (selectPhys mark fs (h (SaltWire.index entry h i)) = none → Active (i+1) j →
      ∃ t n c, Steps SignerLog.image (reply s (h (SaltWire.index entry h i))) n c t ∧
        ScanKept entry tree h mark fs (i+1) j t) := by
  have d := scan.1
  let a := h (SaltWire.index entry h i)
  have small : DigestGate.ticks a ≤ 2 := by unfold DigestGate.ticks; split <;> decide
  obtain ⟨prep,op,_,_⟩ := call d
  have hash := ExitLink.hash (h := h) op.op op.mode op.valid
  rw [op.input] at hash
  obtain ⟨u,run,pc,f,mem⟩ := route d d.target a
  have pre : ExitLink SignerLog.image h s u (12+1+(59+DigestGate.ticks a)) :=
    ((ExitLink.steps prep).trans hash).trans (ExitLink.steps run)
  have bound := (f.regs .x26 (by decide)).trans d.bound
  have ix := (f.regs .x25 (by decide)).trans d.ix
  cases pick : Uniform2752.Digest.pick mark a with
  | none =>
    have atSkip : u.pc = 0x1364 := by rw [pc,DigestGate.nextPC,pick]; rfl
    have sk := skip_steps installed.exit atSkip d.live ix bound
    have none : selectPhys mark fs a = Option.none := by rw [selectPhys,pick]; rfl
    refine ⟨.inl ⟨none,fun more => ?_⟩,fun _ more => ?_⟩
    · exact ⟨_,(pre.trans (ExitLink.steps sk)).weaken (by omega),KeptSteps.direct_exact scan f more⟩
    · exact ⟨_,_,_,run.trans sk,KeptSteps.direct_exact scan f more⟩
  | some p =>
    have atJump : u.pc = 0x1360 := by rw [pc,DigestGate.nextPC,pick]; rfl
    obtain ⟨n,c,v,check,le,cap,out⟩ :=
      history d d.both.bitmap d.carry.saved.limits d.both.log pick
        (t := u.setPC 0x1378) rfl (f.setPC _) (fun x => mem x)
    have path := pre.trans (ExitLink.steps ((SignerLog.Scan.jump' atJump).trans check))
    rcases out with ⟨miss,vp,adv⟩|⟨sel,pay⟩
    · have live := d.live
      have sk := restore_steps installed.exit installed.back vp (i := i+1)
        (by unfold Active at live; omega) live.1 adv.counter
        ((adv.keep .x26 (by decide)).trans d.bound)
      refine ⟨.inl ⟨miss,fun more => ?_⟩,fun _ more => ?_⟩
      · exact ⟨_,(path.trans (ExitLink.steps sk)).weaken (by omega),KeptSteps.marked_exact scan adv more⟩
      · exact ⟨_,_,_,((run.trans (SignerLog.Scan.jump' atJump)).trans check).trans sk,
          KeptSteps.marked_exact scan adv more⟩
    · refine ⟨.inr ⟨p,v,sel,path.weaken (by omega),pay⟩,fun miss _ => ?_⟩
      change selectPhys mark fs a = some p at sel
      rw [sel] at miss
      cases miss

theorem edgeKept (scan : ScanKept entry tree h mark fs i j s) :
    EdgeKept entry tree h mark fs i j s (h (SaltWire.index entry h i)) :=
  (edgeKept_with_skip_steps scan).1

#print axioms edgeKept
#print axioms edgeKept_with_skip_steps
end Alias29.U2752.LogCap
