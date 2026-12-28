import HT3LaunchGroupPair2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The start word of frame 260, at the frame plus 0, lies in the heap area and is none of the words written by the right tip and the stores before it: it is untouched for the list of the right tip writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem right_start_clean :
    untouched (addr 521 :: rightWrites upperWrites 260) (addr 260 + 0) := by
  unfold untouched
  decide +kernel

#print axioms right_start_clean
end Alias29.U2752.HT3.Launch.Group
