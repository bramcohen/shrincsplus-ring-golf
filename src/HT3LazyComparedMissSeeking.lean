import HT3LazyComparedBuiltLive

/-! Statement and proofs; built by the lead before landing.

After a built odd child, a comparison whose labels differ ends at the seek of the same frame, with the
step word of the frame added to the live writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u v z : MachineState} {w ws : List Word} {j : Nat} {l r : Word}

theorem Compared.miss_seeking (b : Built m s u v w ws (2*j+1) r) (c : Compared m v z j l r)
    (miss : TopSeek.label v r ≠ TopSeek.label v l) :
    Seeking m s z ((addr j+24) :: (ws ++ w)) j :=
  Compared.seek_from_live b c miss (Compared.built_live b c)

#print axioms Compared.miss_seeking
end Alias29.U2752.HT3.Launch.Group
