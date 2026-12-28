import HT3LazyComparedMissSeeking
import HT3LazyComparedDrained

/-! Statement and proofs; built by the lead before landing.

After a built odd child, a comparison whose labels differ drains the frame: the seek from the
comparison state feeds the drained state, over the history of the child extended by the earlier writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u v z : MachineState} {w ws : List Word} {j : Nat} {l r : Word}

theorem Compared.built_drained (b : Built m s u v w ws (2*j+1) r) (c : Compared m v z j l r)
    (miss : TopSeek.label v r ≠ TopSeek.label v l) : Drained m s v z (ws ++ w) j :=
  c.drained miss (Compared.miss_seeking b c miss)

#print axioms Compared.built_drained
end Alias29.U2752.HT3.Launch.Group
