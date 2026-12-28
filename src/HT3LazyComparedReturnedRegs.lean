import HT3LaunchGroupCompare2752
import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

After the comparison, the insertion that returns preserves every register outside the scratch registers and the registers the insertion changes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z u : MachineState} {j : Nat} {l r b : Word} {a : BitVec 256} {p : Nat}

theorem Compared.returned_regs (c : Compared m v z j l r) (out : Matched.Inserted b z u a 0 p) :
    RegsPreserved (TopSeek.scratch ++ Matched.changed) v u :=
  c.regs.trans out.regs (by decide) (by decide)

#print axioms Compared.returned_regs
end Alias29.U2752.HT3.Launch.Group
