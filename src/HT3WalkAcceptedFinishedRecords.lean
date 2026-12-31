import HT3WalkFinishedRecords
import HT3RootReturn2752

/-! Statement and proofs; built by the lead before landing.

An accepted root return keeps the aligned records of the finished frames. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem accepted_finished_records {s t : MachineState} {H : Alias29.U2752.Top.Heap} {ra : Word}
    {m n i j : Nat} (fin : Alias29.U2752.Top.Mem.FinishedFrames s H 1)
    (inside : ∀ j, 2 ≤ j → j < 412 → ∀ e ∈ (H j).es,
      e.li < (H (2 * j)).es.length ∧ e.ri < (H (2 * j + 1)).es.length)
    (out : Alias29.U2752.HT3.Root.Accepted s t ra m n i j) : Records t :=
  Records.congr (s := s) (t := t) out.mem (finished_records fin inside)

#print axioms accepted_finished_records
end Alias29.U2752.SignerLog.HT3Walk
