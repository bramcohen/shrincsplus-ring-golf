import SignLogNarrow2752
import SignLogJoin2752
import SignFirstScan

/-! The single seed request of the failure-log image and the following
reload of the header. The old and new signers supply the same seed input.
The reply, register state and stored header are image independent. -/
namespace Alias29.U2752.SignerLog.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {s entry : MachineState} {h : Hash} {mark : Mark}

theorem seed_call (pc : s.pc = 0x1154)
    (same : ∀ p ∈ [0,8,48,56,64,72], s.getMem p = entry.getMem p) :
    Call image s (Seed.request s) 19 19 (seed entry) := by
  have c := Seed.call pc same
  have eq := fetch_eq (Seed.request s) (fun _ => by
    change Clear 0x11a0
    unfold Clear
    decide)
  exact ⟨before_seed (.inr pc) c.prep,
    ⟨eq.trans c.atHash.op,c.atHash.mode,c.atHash.valid,c.atHash.input⟩,c.one,c.dst⟩

private theorem finish_at : CodeAt image 0x11a4 Seed.finishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem finish (state : s.getReg .x2 = 0x18d0) (a : BitVec 256) :
    Steps image (Seed.reply s a) 10 10 (Seed.done s a) := by
  have ok : Seed.finish.res.obligs (Seed.reply s a) := by
    change accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]
    decide
  exact symRun_sound Seed.finish finish_at _ rfl ok

private theorem resume_at : CodeAt image 0x11cc resumeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem reload (d : FirstResume entry h mark s) :
    Steps image s 28 28 (tested (resumed s) 0) := by
  have ok : resume.res.obligs s := by
    change accessValid (s.getReg .x2 + 0) 8 = true ∧
      accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [d.state]
    decide
  have run : Steps image s 21 21 (resumed s) := symRun_sound resume resume_at s d.pc ok
  have counter : (resumed s).getReg .x25 = 0 := by
    change s.getMem (s.getReg .x2) = _
    rw [d.state,d.index]
  exact run.trans (Scan.restore_steps' (j := 0) rfl (by decide) counter rfl)

#print axioms seed_call
#print axioms finish
#print axioms reload
end Alias29.U2752.SignerLog.Startup
