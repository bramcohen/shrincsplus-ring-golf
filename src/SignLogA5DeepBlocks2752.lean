import SignLogA5FirstAppend2752

/-! See SignLogA5DeepRow2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores (atByte)
open Stores.Owner (Height framePtr Lazy)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {s t u v : MachineState} {j n k i r : Nat}

private def blocks (h : Height) : Walk.Blocks :=
  [(loc h.seek 39,(ownerCode.drop 39).take 16)]

private theorem old (h : Height) : Walk.Placed Signer.image (blocks h) :=
  ⟨CodeAt.sub h.site.code 39 16 (by decide),trivial⟩

private theorem new (h : Height) : Walk.Placed image (blocks h) := by
  cases h <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

theorem compareRun (pc : s.pc = loc h.seek 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = loc h.seek (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 := by
  obtain ⟨t,run,rest⟩ := h.site.shared.compare pc more valid
  have ok : Walk.ownerCheck (blocks h) 4 s.pc := by rw [pc]; cases h <;> decide +kernel
  exact ⟨t,Walk.ownerSteps (old h) (new h) ok run le_rfl,rest⟩

theorem exhaustRun (pc : s.pc = loc h.seek 39) (stop : past s = true) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = loc h.seek 51 ∧ Cursor s t := by
  obtain ⟨t,run,rest⟩ := h.site.shared.exhaust pc stop
  have ok : Walk.ownerCheck (blocks h) 1 s.pc := by rw [pc]; cases h <;> decide +kernel
  exact ⟨t,Walk.ownerSteps (old h) (new h) ok run le_rfl,rest⟩

theorem advanceRun (pc : s.pc = loc h.seek 51) (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = h.seek ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨t,run,rest⟩ := h.site.shared.advance pc valid
  have ok : Walk.ownerCheck (blocks h) 4 s.pc := by rw [pc]; cases h <;> decide +kernel
  exact ⟨t,Walk.ownerSteps (old h) (new h) ok run le_rfl,rest⟩

theorem matchedRun (h : Height) : Matched image h.seek 90 := by
  intro s pc valid
  obtain ⟨t,run,rest⟩ := h.site.matched pc valid
  have ok : Walk.ownerCheck (blocks h) 5 s.pc := by rw [pc]; cases h <;> decide +kernel
  exact ⟨t,Walk.ownerSteps (old h) (new h) ok run le_rfl,rest⟩

#print axioms compareRun
#print axioms exhaustRun
#print axioms advanceRun
#print axioms matchedRun
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
