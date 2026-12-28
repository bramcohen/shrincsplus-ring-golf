import HT3LazyAdvancedLeftTip

/-! Statement and proofs; built by the lead before landing.

At an advanced state whose two prefix labels agree, a completed frame-260 child that starts at the
right tip of frame 521 becomes a completed node from the left tip of frame 520, preserving the writes of
the whole pair: the unequal-label outcome of the advance contradicts the agreement, and the equal-label
outcome supplies the crossing and the right tip. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s x z₀ y t f z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {i k j : Nat}

theorem Advanced.pair_history (a : Advanced m h s x z₀ y t f i k j)
    (agree : TopSeek.label x 0x3c5790 = TopSeek.label x 0x3c3030)
    (root : Loaded m h seed ra sp s)
    (child : Built m s f z ([addr 521] ++ rightWrites upperWrites 260) (parentWrites 260) 260
      (word f (addr 260) 0)) :
    Built m s y z upperWrites (pairWrites 260) 260 (word f (addr 260) 0) := by
  rcases a.result with ⟨ne,_⟩ | ⟨_,_,_,u,_,cross,_,tip,_,_⟩
  · exact absurd agree ne
  · exact right_pair_assembly root (a.left_tip agree) cross tip child

#print axioms Advanced.pair_history
end Alias29.U2752.HT3.Launch.Group.Lazy
