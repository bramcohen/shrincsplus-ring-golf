import HT3LaunchGroupPair2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The child link word of the installed frame 130, at the frame plus 16, is untouched across the writes of frame 260
followed by the frame 521 store and the right tip writes. -/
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

theorem cross130_node_clean :
    untouched (across (parentWrites 260 ++ (addr 521 :: rightWrites upperWrites 260)) 130) (addr 130 + 16) := by
  unfold untouched
  decide +kernel

#print axioms cross130_node_clean
end Alias29.U2752.HT3.Launch.Group
