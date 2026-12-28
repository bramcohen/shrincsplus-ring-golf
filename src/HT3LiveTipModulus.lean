import HT3LiveTipParent

/-! Statement and proofs; built by the lead before landing.

At a seek state on frame j, an empty parent update with the list destination d of the frame gives the
modulus word of the table as the divisor of one. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false

variable {m : Mode} {s u : MachineState} {w : List Word} {j : Nat} {d : Word}

theorem live_tip_modulus (a : Seeking m s u w j)
    (e : EmptyParent u (addr j) (addr (j/2)) d 1) : TopHash.modulus u = divisor 1 := by
  rw [TopHash.modulus,live_tip_parent a e]
  exact e.modulus

#print axioms live_tip_modulus
end Alias29.U2752.HT3.Launch.Group
