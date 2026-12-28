import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

The four words of the fourth record are apart from the cursor word of frame 257. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem fourth_record_cursor_apart :
    ∀ p ∈ [(0x4bbf88 : Word), 0x4bbf88 + 8, 0x4bbf88 + 16, 0x4bbf88 + 24],
      p ≠ Frames.addr 257 + 24 := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide

#print axioms fourth_record_cursor_apart
end Alias29.U2752.HT3.Launch
