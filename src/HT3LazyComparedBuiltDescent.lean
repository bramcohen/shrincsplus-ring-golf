import HT3LazyComparedBuiltDrained

/-! Statement and proofs; built by the lead before landing.

After a built odd child, a comparison whose labels differ descends in 18 steps through the drained row
to the seek of the left child, keeping all memory, over the history of the child extended by the
earlier writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u v z : MachineState} {w ws : List Word} {j : Nat} {l r : Word}

theorem Compared.built_descent (b : Built m s u v w ws (2*j+1) r) (c : Compared m v z j l r)
    (miss : TopSeek.label v r ≠ TopSeek.label v l) (row : DrawRow v j) :
    ∃ x, Steps m.image z 18 18 x ∧ Seeking m s x ((addr j+24) :: (ws ++ w)) (2*j) ∧
      TopSeek.Kept z x :=
  (Compared.built_drained b c miss).down row

#print axioms Compared.built_descent
end Alias29.U2752.HT3.Launch.Group
