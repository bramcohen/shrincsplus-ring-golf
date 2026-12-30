import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

The start word of frame 129 is unchanged by the left comparison in frame 256: the comparison changes only the step word of frame 256. -/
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

variable {m : Mode} {h : Hash} {s z y u v t : MachineState} {k : Nat} {w : List Word}

theorem compare_right64_keep (b : Compared256 m h s z y t k) :
    word t (addr 129) 0 = word y (addr 129) 0 := by
  have keep := b.result.keep (addr 129 + 0) (by decide)
  rw [word, word, show alignToDword (BitVec.ofNat 64 0) = 0 from rfl, keep]

#print axioms compare_right64_keep
end Alias29.U2752.HT3.Launch.Group
