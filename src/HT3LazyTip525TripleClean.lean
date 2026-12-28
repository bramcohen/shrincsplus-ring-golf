import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The triple word of the installed frame 525, at the frame plus 40, is untouched across the parent writes of frame 130, the pair writes of frame 261, the middle writes and the right tip writes of frame 262. -/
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

theorem tip525_triple_clean :
    untouched (rightWrites (across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) 262) (addr 525 + 40) := by
  unfold untouched
  decide +kernel

#print axioms tip525_triple_clean
end Alias29.U2752.HT3.Launch.Group
