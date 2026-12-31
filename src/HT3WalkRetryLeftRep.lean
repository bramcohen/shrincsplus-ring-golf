import Top2752ScanRoot

/-! Statement and proofs; built by the lead before landing.

After a retry the left root subtree is still represented by the returned half. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem retry_left_rep {T : Leaves} {s t : MachineState} {x : Half}
    (h : RootOut 0x5808 T s t (.retry x)) : Rep t rootShapes.1 x.l := by
  obtain ⟨-, -, u, -, -, -, rl, -, -, -, -, same⟩ := h
  exact Rep.congr _ _ (fun p _ => same p) rl

#print axioms retry_left_rep
end Alias29.U2752.Top.Mem
