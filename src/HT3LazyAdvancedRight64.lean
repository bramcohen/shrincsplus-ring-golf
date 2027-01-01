import HT3LaunchLazyLoaded2752
import HT3LazyAfterRefillRight64
import HT3LazyMissRight64Transport

/-! Statement and proofs; built by the lead before landing.

When the two labels differ, an advance after an append leaves the right child of frame 129 at the old right label. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.right_start {m : Mode} {h : Hash} {s x z y t f : MachineState} {i k j : Nat}
    (a : Advanced m h s x z y t f i k j) (ne : label x 0x3c5790 ≠ label x 0x3c3030) :
    word f (addr 129) 0 = 0x3c5790 := by
  rcases a.result with ⟨_, v, u, b, _, d, _, out, _⟩ | ⟨eq, _⟩
  · exact (miss_right64_transport d out).trans (a.prior.source.right_start ne)
  · exact absurd eq ne

#print axioms Advanced.right_start
end Alias29.U2752.HT3.Launch.Group.Lazy
