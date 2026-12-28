import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At a seek state on frame j, an empty parent update gives the parent of the table as the address of frame
j/2. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u : MachineState} {w : List Word} {j : Nat} {d : Word}

theorem live_tip_parent (a : Seeking m s u w j)
    (e : EmptyParent u (addr j) (addr (j/2)) d 1) : TopHash.parent u = addr (j/2) := by
  rw [TopHash.parent,a.frame]
  exact e.parent

#print axioms live_tip_parent
end Alias29.U2752.HT3.Launch.Group
