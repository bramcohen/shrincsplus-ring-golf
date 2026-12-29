import HT3WorkspaceFrame
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

A step that keeps the words below the heap and above the first record leaves the caller's memory unchanged. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem CallerFrame.of_entry {t u : MachineState} (above : FirstEntry.AboveRecord t u)
    (below : FirstEntry.BelowHeap t u) : CallerFrame t u := by
  intro q b
  unfold CallerAddr at b
  rcases b with low | mid | high
  · exact below q (.inl low)
  · exact below q (.inr ⟨mid.1, by omega⟩)
  · exact above q (by omega)

#print axioms CallerFrame.of_entry
end Alias29.U2752.HT3.Launch
