import SignLogCapIssuePrefix2752
import SignLogCapIssueRetry2752

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogCap
open SignerLog.History (im)
open KeygenPath (selfRunUntil)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {z s : MachineState} {h : Hash} {top : Top} {P : MachineState → Prop}

theorem Arrived.continueWith (past : Arrived z h s) (rest : Issued.Path h im True P s) :
    Issued.Path h im True P z := by
  unfold Arrived at past
  induction past with
  | next eq => exact eq.symm ▸ rest
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | miss bad _ | fault bad _ _ _ | stop bad _ _ _ => contradiction

theorem miss (pc : s.pc = 0x1010) (bad : s.getReg .x10 = 0) :
    Issued.Path h im True P s := by
  have code : CodeAt im 0x1010 [0x00051463,0x3580006f] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have op : fetch im s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.BNE .x10 .x0 8)) = some (s.setPC 0x1014) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      bne_iff_ne, show s.getReg .x0 = 0 from rfl, pc, if_neg (not_not.mpr bad)]
    rfl
  have jump : fetch im (s.setPC 0x1014) = some (.base (.JAL .x0 0x358)) :=
    (CodeAt.fetch_at code 1 _ rfl _ rfl).trans rfl
  have run : Steps im s 2 2 (s.setPC 0x136c) := .step op step (.step jump rfl (.refl _))
  exact .steps run (rejectPath rfl)

def Boot (z : MachineState) (h : Hash) (top : Top) : Prop :=
  (∃ t, Arrived z h t ∧ t.pc = 0x1010 ∧ t.getReg .x10 = 0) ∨
  ∃ tree mark, top tree mark ∧ Ready z tree h mark 0 0
    (evalWithAnswerFn h (selfRunUntil im (fun u => u.pc = 0x1238) CYCLE_LIMIT z)).1

theorem Boot.path (boot : Boot z h top) : Issued.Path h im True (ready z h top (2^25) 15) z := by
  rcases boot with ⟨t,past,pc,bad⟩|⟨tree,mark,ok,d⟩
  · exact past.continueWith (miss pc bad)
  · have past : Arrived z h _ := stopped im h (fun u => u.pc = 0x1238) CYCLE_LIMIT z
    exact past.continueWith (.next ⟨past,tree,mark,ok,d⟩)

theorem verify (h : Hash) (m : Message) (pk : PublicKey) :
    Issued.Verify sub Signer.IssueWire.wire h m pk (Issued.SplitSalt.ask m)
      (Signer.IssueWire.accepts h m pk) :=
  Signer.IssueWire.verify h m pk

end Alias29.U2752.SignerLog.CapIssue
