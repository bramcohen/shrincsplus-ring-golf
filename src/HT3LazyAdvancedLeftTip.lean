import HT3LazyRightPairAssembly
import HT3LaunchLazyLoaded2752

/-! Statement and proofs; built by the lead before landing.

At an advanced state whose two prefix labels agree, the append run ended at the left tip of frame 520:
the other outcome of the append contradicts the agreement. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s x z y t f : MachineState} {i k j : Nat}

theorem Advanced.left_tip (a : Advanced m h s x z y t f i k j)
    (agree : TopSeek.label x 0x3c5790 = TopSeek.label x 0x3c3030) :
    Tip m h s y t upperWrites 520 0x4bc690 := by
  rcases a.prior.outcome with ⟨ne,_⟩ | ⟨_,_,_,_,tip,_⟩
  · exact absurd agree ne
  · exact tip

#print axioms Advanced.left_tip
end Alias29.U2752.HT3.Launch.Group.Lazy
