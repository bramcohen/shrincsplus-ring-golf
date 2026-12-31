import HT3WalkFinishedLayout
import HT3RootReturn2752

/-! Statement and proofs; built by the lead before landing.

With every frame above the root finished, the recovery entry is ready for the root search. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem recovery_ready {s : MachineState} {H : Heap}
    (pc : s.pc = TopCombine.loc 0x5808 318) (x4 : s.getReg .x4 = addr 1)
    (x6 : s.getReg .x6 = addr 1) (st : Static s 1) (fin : FinishedFrames s H 1)
    (saved : TopCall.Saved s 0x1010) :
    Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 (H 2).use.length (H 3).use.length :=
  ⟨pc, x4.trans x6.symm, (finished_layout x4 st fin).children, saved⟩

#print axioms recovery_ready
end Alias29.U2752.Top.Mem
