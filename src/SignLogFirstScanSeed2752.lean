import SignLogNarrow2752
import SignLogCapInstalled2752
import SignFirstScan

/-! The single seed request of the failure-log image and the following
reload of the header. The old and new signers supply the same seed input.
The installed resume path calls the cap helper before restoring
the scan registers. At PAID = 0 it gives the full first scan limit. -/
namespace Alias29.U2752.SignerLog.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
attribute [local irreducible] SaltWire.index SaltWire.hide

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

/-- The installed resume helper returns to the common restore and guard
with both counters zero. -/
def scanStart (s : MachineState) :=
  (restored (LogCap.resumed s)).setPC (LogCap.guardPC 0 0)

theorem reload (d : FirstResume entry h mark s) :
    Steps image s 33 33 (scanStart s) :=
  LogCap.resume_steps LogCap.installed d.pc d.state (i := 0) (j := 0)
    (by decide) (by decide) d.index (by rw [d.paid]; rfl)

/-- `Live` counts history against 26. At the first scan, before any paid
visit, its register and memory facts also hold for the capped signer. -/
theorem reload_live (d : FirstResume entry h mark s) :
    Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) (scanStart s) := by
  have paid : (s.getMem 0x18d8).toNat = 0 := by rw [d.paid]; rfl
  have bound : (scanStart s).getReg .x26 = LogCap.limit 0 :=
    LogCap.returned_limit (s := LogCap.called s) d.state paid (by decide)
  have old := d.run.2
  have msg := d.saved.message
  exact ⟨old.fuel,old.slot,old.paid,old.length,old.tape,
    ⟨rfl,⟨rfl,msg 48 (by decide),msg 56 (by decide),msg 64 (by decide),msg 72 (by decide),rfl⟩,
      old.ready.lo,old.ready.hi,old.ready.ix,bound⟩,
    ⟨d.state,rfl,rfl,rfl,rfl,rfl,rfl,rfl,old.target.table,old.target.tokens⟩,old.tables⟩

#print axioms seed_call
#print axioms finish
#print axioms reload
#print axioms reload_live
end Alias29.U2752.SignerLog.Startup
