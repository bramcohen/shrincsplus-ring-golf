import Top2752ScanRoot

/-! Statement and proofs; built by the lead before landing.

After a retry the frame register carries the top frame address of the incoming state. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr)
set_option autoImplicit false

theorem retry_frame {T : Leaves} {s t : MachineState} {x : Half}
    (h : RootOut 0x5808 T s t (.retry x)) (x28 : s.getReg .x28 = addr 823) :
    t.getReg .x4 = addr 823 := by
  obtain ⟨-, -, u, -, regs, -, -, -, -, x4, -, -⟩ := h
  rw [x4, regs .x28 (by decide)]
  exact x28

#print axioms retry_frame
end Alias29.U2752.Top.Mem
