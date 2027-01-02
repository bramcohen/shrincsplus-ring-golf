import SignLogHeadSeek2752

/-! Dispatch at the three lower seek PCs of the log signer. HT0 uses
the short seek. HT1 and HT2 use the longer variant, whose full exit
is sixteen instructions later. The installed windows include the
capped signer call at instruction 38. -/
namespace Alias29.U2752.SignerLog.RootSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LowerSeek (Site)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {base : Word} {s : MachineState}

theorem shared (site : Site base) : LogHeap.Seek.Window image base := by
  cases site with
  | ht0 => exact ⟨.ht0, LogHeap.Seek.installed .ht0⟩
  | ht1 => exact ⟨.ht1, LogHeap.Seek.installed .ht1⟩
  | ht2 => exact ⟨.ht2, LogHeap.Seek.installed .ht2⟩

theorem seek (site : Site base) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s (seekCost s) (seekCost s) t ∧ t.pc = loc base (LowerSeek.seekPC base s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  refine LogHeap.Seek.seek ?_ pc span
  cases site with
  | ht0 => exact .inl ⟨LogHeap.Seek.installed .ht0, rfl⟩
  | ht1 =>
    exact .inr ⟨by decide, shared .ht1, CodeAt.sub (LogHeap.Seek.installed .ht1) 1 3 (by decide)⟩
  | ht2 =>
    exact .inr ⟨by decide, shared .ht2, CodeAt.sub (LogHeap.Seek.installed .ht2) 1 3 (by decide)⟩

#print axioms shared
#print axioms seek
end Alias29.U2752.SignerLog.RootSeek
