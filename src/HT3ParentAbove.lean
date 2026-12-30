import HT3LaunchRetained2752

/-! Statement and proofs; built by the lead before landing.

The first parent step keeps every word at or above the end of the first record, so the words above the record are still those of the state before the record. -/
namespace Alias29.U2752.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstEntry (Parent AboveRecord)
set_option autoImplicit false

theorem FirstEntry.Parent.above_trans {t u w : MachineState} (parent : Parent u w)
    (above : AboveRecord t u) : AboveRecord t w :=
  fun q hi => (parent.above q hi).trans (above q hi)

#print axioms FirstEntry.Parent.above_trans
end Alias29.U2752.HT3
