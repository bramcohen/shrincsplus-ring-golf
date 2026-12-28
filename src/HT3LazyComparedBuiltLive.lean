import HT3LazyComparedTree
import HT3LazyComparedSeekFromLive

/-! Statement and proofs; built by the lead before landing.

After a built odd child, the comparison with a pending left label keeps the live heap, extended by the
step word of the parent frame. -/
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

variable {m : Mode} {s u v z : MachineState} {w ws : List Word} {j : Nat} {l r : Word}

theorem Compared.built_live (b : Built m s u v w ws (2*j+1) r) (c : Compared m v z j l r) :
    LiveHeap s z ((addr j + 24) :: (ws ++ w)) := by
  have lim := b.bounds.2
  exact c.live b.live (compare_tree_ne (j := j) (by omega))

#print axioms Compared.built_live
end Alias29.U2752.HT3.Launch.Group
