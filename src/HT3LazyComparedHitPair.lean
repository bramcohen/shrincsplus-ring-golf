import HT3LaunchGroupCompare2752
import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

A comparison whose two labels agree ends in the sibling pair of the frame: the other outcome
contradicts the agreement. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z : MachineState} {j : Nat} {l r : Word}

theorem Compared.hit_pair (c : Compared m v z j l r)
    (hit : TopSeek.label v r = TopSeek.label v l) : Launch.SiblingPair m v z (Frames.addr j) l r := by
  rcases c.outcome with ⟨_,pair,_⟩ | ⟨ne,_,_,_⟩
  · exact pair
  · exact absurd hit ne

#print axioms Compared.hit_pair
end Alias29.U2752.HT3.Launch.Group
