import HT3WalkFinishedLists
import HT3RootReturn2752

/-! Statement and proofs; built by the lead before landing.

An accepted root return keeps the lists of the finished frames. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem accepted_finished_lists {s t : MachineState} {H : Alias29.U2752.Top.Heap} {ra : Word}
    {m n i j : Nat} (fin : Alias29.U2752.Top.Mem.FinishedFrames s H 1)
    (out : Alias29.U2752.HT3.Root.Accepted s t ra m n i j) : Lists t :=
  Lists.congr (s := s) (t := t) out.mem (lists_of_finished fin)

#print axioms accepted_finished_lists
end Alias29.U2752.SignerLog.HT3Walk
