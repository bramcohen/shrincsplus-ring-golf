import HT3LaunchGroupCompare2752
import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

After the comparison, the insertion that returns keeps the mode register at zero. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z u : MachineState} {j : Nat} {l r b : Word} {a : BitVec 256} {p : Nat}

theorem Compared.returned_mode (c : Compared m v z j l r) (out : Matched.Inserted b z u a 0 p) :
    u.getReg .x7 = 0 :=
  (out.regs .x7 (by decide)).trans c.mode

#print axioms Compared.returned_mode
end Alias29.U2752.HT3.Launch.Group
