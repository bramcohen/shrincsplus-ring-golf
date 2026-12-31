import HT3WalkInitialTwins
import Top2752ScanVisit

/-! Statement and proofs; built by the lead before landing.

After the frame setup the twin register holds the twin word of the initial child shapes. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem initial_twin_register {base : Word} {s z : MachineState}
    (e : Alias29.U2752.HT3.Frames.Exit base s z) (l r : Shape) :
    z.getReg .x26 = twinWord ((St.init l).twins || (St.init r).twins || false) := by
  rw [initial_twins l, initial_twins r, e.saved]
  rfl

#print axioms initial_twin_register
end Alias29.U2752.Top.Mem
