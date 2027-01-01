import R9aPaymentDispatch2752
import ReaderWriterScan2752

/-! Scan induction with the stored top bank. See R9aPaymentSearch2752.md. -/
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (TopBank ScanB)
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.Scan (failedStage)
open SignerLog.History (im)
open SignerLog.Reader (Plan)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

namespace Writer
variable {z s t tree T : MachineState} {h : Hash} {a : Plan}
    {fs : Uniform2752.Loop.History Place} {i j : ℕ}

def PaymentsB (z tree T : MachineState) (h : Hash) (a : Plan)
    (output : ℕ → Place → Prop) : Prop :=
  ∀ i j fs s, Arrived z h s → ScanB z tree h a.mark fs i j s →
    ∀ p, selectPhys a.mark fs (a.word i) = some p →
    ∀ u, Paying s u i (a.word i) p → ∀ n c, Steps im (reply s (a.word i)) n c u →
      c ≤ 413 → Arrived u h T →
      (∃ v row, Arrived u h v ∧ Back z tree h a.mark fs i j p row v ∧
        v.getReg .x10 = 0 ∧ TopBank v ∧ a.failed i (failedStage row)) ∨ output i p

variable {output : ℕ → Place → Prop}

theorem follow_banked (run : Arrived z h T) (halt : Issued.Halt im T)
    (words : ∀ u, a.word u = h (SaltWire.index z h u))
    (paid : PaymentsB z tree T h a output)
    (fuel : ℕ) (bound : i + fuel = 2^25)
    (arr : Arrived z h s) (scan : ScanB z tree h a.mark fs i j s)
    (past : a.Past i j fs) : Selected a output := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live
    unfold Active at live
    omega
  | succ fuel ih =>
    obtain ⟨n,c,u,step,cap,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rw [← words i] at step route
    rcases route with ⟨miss,cut⟩|⟨p,sel,pay⟩
    · have next := live_cut here run halt cut
      exact ih (by omega) here next (past.skip miss)
    rcases paid i j fs s arr scan p sel u pay n c step cap (here.peel run halt) with
      ⟨v,row,visit,back,zero,bank,bad⟩|done
    · obtain ⟨e,again,cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans visit).trans again
      have next := live_cut atE run halt cut
      exact ih (by omega) atE next (past.retry sel bad)
    exact ⟨i,j,fs,p,scan.1.live,past,sel,done⟩

theorem from_banked (run : Arrived z h T) (halt : Issued.Halt im T)
    (words : ∀ u, a.word u = h (SaltWire.index z h u))
    (paid : PaymentsB z tree T h a output) (arr : Arrived z h s)
    (ready : ∃ fs, ScanB z tree h a.mark fs 0 0 s) : Selected a output := by
  obtain ⟨fs,scan⟩ := ready
  have nil : fs = [] := List.length_eq_zero_iff.mp scan.1.length
  subst fs
  exact follow_banked run halt words paid (2^25) rfl arr scan a.start

#print axioms follow_banked
#print axioms from_banked
end Writer
end Alias29.U2752.SignerLog.CapIssue
