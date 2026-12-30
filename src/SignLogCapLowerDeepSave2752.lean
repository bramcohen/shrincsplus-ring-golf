import SignLogCapLowerTwins2752
import SignLogHeadCalls2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open LowerFrames (seekPC)
open LogHeads (appendPC append_call appending)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {l : Layer} {s : MachineState} {n : Nat}

def resumed (l : Layer) (s : MachineState) :=
  ((LogHeads.Append.loaded (appending l s)).setReg .x16 (LogHeads.Append.pointer s (s.getReg .x4))).setPC (appendPC l + 4)

theorem deeper (pc : s.pc = appendPC l) (frame : TopHash.Span (s.getReg .x4) 64)
    (deep : LogHeads.Append.parent s ≠ s.getReg .x6) :
    Steps SignerLog.image s 5 5 (resumed l s) := by
  have valid := frame.valid 20 4 (by decide) (by decide) (by decide)
  have start := frame.valid 0 4 (by decide) (by decide) (by decide)
  rw [show s.getReg .x4 + 0 = s.getReg .x4 from BitVec.add_zero _] at start
  have run := LogHeads.Append.deeper (s := appending l s) LogHeads.Append.entrySite
    rfl valid start deep
  rw [show (appending l s).getReg .x1 &&& ~~~1#64 = appendPC l + 4 by
    change (appendPC l + 4) &&& ~~~1#64 = _
    cases l <;> decide] at run
  exact (append_call pc).trans run

theorem deep_save (pc : s.pc = appendPC l) (frame : TopHash.Span (s.getReg .x4) 64)
    (deep : LogHeads.Append.parent s ≠ s.getReg .x6) (zero : s.getReg .x7 = 0)
    (layout : TopTwins.Layout (resumed l s) n) :
    ∃ t k, Steps SignerLog.image s k k t ∧ k ≤ 7*n + 10 ∧
      Scanned (seekPC l) (Tip.matched l) (resumed l s) t n := by
  have pos : (resumed l s).pc = TopSeek.loc (seekPC l) (Tip.matched l + 43) := by
    cases l <;> rfl
  have mode : (resumed l s).getReg .x7 = 0 := zero
  obtain ⟨t,k,path,cost,w⟩ := Meter.scan (Tip.site l) (exit_at l) (twins l) mode pos layout
  rw [mode,show TopTwins.charge 0 = 3 from rfl] at path
  exact ⟨t,_,(deeper pc frame deep).trans path,by omega,w⟩

#print axioms deeper
#print axioms deep_save
end Alias29.U2752.OwnerMatched.Meter
