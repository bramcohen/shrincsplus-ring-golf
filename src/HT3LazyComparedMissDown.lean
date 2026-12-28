import HT3LazyComparedDrained

/-! Statement and proofs; built by the lead before landing.

A comparison whose two labels differ ends at the seek of the same frame, and the drained row descends
in 18 steps to the seek of the left child, keeping all memory. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s u v : MachineState} {j : Nat} {l r : Word} {w : List Word}

theorem Compared.miss_down (c : Compared m u v j l r) (miss : TopSeek.label u r ≠ TopSeek.label u l)
    (seek : Seeking m s v ((addr j+24) :: w) j) (row : DrawRow u j) :
    ∃ x, Steps m.image v 18 18 x ∧ Seeking m s x ((addr j+24) :: w) (2*j) ∧ TopSeek.Kept v x :=
  (c.drained miss seek).down row

#print axioms Compared.miss_down
end Alias29.U2752.HT3.Launch.Group
