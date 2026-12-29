import HT3LiveThirdReturnRef
import HT3LiveRowNonroot

/-! Statement and proofs; built by the lead before landing.

After the third return, the frame 257 address differs from the root register. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.nonroot {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) :
    Frames.addr 257 ≠ w.getReg .x6 :=
  Group.live_row_nonroot (j := 257) (by decide) (by decide) (ThirdReturn.ref_reg a e b)

#print axioms ThirdReturn.nonroot
end Alias29.U2752.HT3.Launch
