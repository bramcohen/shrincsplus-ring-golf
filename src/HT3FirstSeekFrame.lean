import HT3EntryCallerFrame
import HT3FirstParentFrame

/-! Statement and proofs; built by the lead before landing.

From the words kept above the first record and below the heap, the first parent leaves the caller's addresses as they were before the record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem CallerFrame.firstSeek {t u w : MachineState} (above : FirstEntry.AboveRecord t u)
    (below : FirstEntry.BelowHeap t u) (parent : FirstEntry.Parent u w) : CallerFrame t w :=
  (CallerFrame.of_entry above below).trans (CallerFrame.firstParent parent)

#print axioms CallerFrame.firstSeek
end Alias29.U2752.HT3.Launch
