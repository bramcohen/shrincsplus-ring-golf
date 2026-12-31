import HT3LazyComparedPreserves
import HT3LaunchGroupDecision2752

/-! Statement and proofs; built by the lead before landing.

The first comparison after the 129 group keeps every word outside the group writes and the step word of frame 64. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s t u v x z : MachineState}

theorem Decision64.preserves (d : Decision64 m h s t u v x z) :
    Preserves v z ([addr 64 + 24] ++ groupWrites 129) slots129.parent :=
  d.before.group.preserved.trans (d.compared.preserves (by decide) slots129.parent) le_rfl le_rfl

#print axioms Decision64.preserves
end Alias29.U2752.HT3.Launch.Group
