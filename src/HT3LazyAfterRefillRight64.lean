import HT3LaunchRefillMatch2752
import HT3LazyPreparedRight64
import HT3LazyRefilledRight64
import HT3LazyCompareRight64Keep

/-! Statement and proofs; built by the lead before landing.

When the two labels differ, the refill leaves the right start word of frame 129 as it was. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterRefill.right_start {m : Mode} {h : Hash} {s x z t : MachineState} {i : Nat}
    (a : AfterRefill m h s x z t i) (ne : label x 0x3c5790 ≠ label x 0x3c3030) :
    word t (addr 129) 0 = 0x3c5790 := by
  rcases a.outcome with ⟨_,_,_,y,k,_,_,b⟩ | ⟨eq,_⟩
  · exact (compare_right64_keep b).trans (b.source.right_start.trans a.source.right_start)
  · exact absurd eq ne

#print axioms AfterRefill.right_start
end Alias29.U2752.HT3.Launch.Group
