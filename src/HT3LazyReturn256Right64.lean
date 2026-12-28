import HT3LaunchReturn2562752

/-! Statement and proofs; built by the lead before landing.

The start word of frame 129 is unchanged by the second record append in frame 256: the word is below the start word of the appended slot and is not the frame. -/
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

variable {m : Mode} {h : Hash} {s t v u : MachineState}

theorem return256_right64 (d : Return256 m h s t v u) :
    word u (addr 129) 0 = word t (addr 129) 0 := by
  have keep : u.getMem (addr 129 + 0) = t.getMem (addr 129 + 0) := by
    apply d.append.keep (addr 129 + 0) (by rw [d.input.frame]; decide) (by decide)
    rw [d.input.start, d.input.slot]
    decide
  rw [word, word, show alignToDword (BitVec.ofNat 64 0) = 0 from rfl, keep]

#print axioms return256_right64
end Alias29.U2752.HT3.Launch.Group
