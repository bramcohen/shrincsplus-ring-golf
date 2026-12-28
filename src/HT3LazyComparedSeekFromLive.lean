import HT3LazyComparedLink
import HT3LazyComparedMissDown

/-! Statement and proofs; built by the lead before landing.

A comparison of unequal labels after a built odd child ends at the seek of the parent: with the live
heap at the endpoint over the step-word history, the endpoint is a seeking state at the parent. -/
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

theorem Compared.seek_from_live (b : Built m s u v w ws (2*j+1) r) (c : Compared m v z j l r)
    (miss : TopSeek.label v r ≠ TopSeek.label v l)
    (live : LiveHeap s z ((addr j + 24) :: (ws ++ w))) :
    Seeking m s z ((addr j + 24) :: (ws ++ w)) j := by
  rcases c.outcome with hit|⟨_,pc,_,_⟩
  · exact absurd hit.1 miss
  · exact ⟨pc,c.frame,c.mode,b.compare_link,live⟩

#print axioms Compared.seek_from_live
end Alias29.U2752.HT3.Launch.Group
