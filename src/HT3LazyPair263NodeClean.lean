import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The child link word of the installed frame 263, at the frame plus 16, is untouched across the parent writes of frame 130, the pair writes of frame 261, the middle writes, the middle writes of frame 131, the right tip writes of frame 263 and the frame 527 store. -/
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

theorem pair263_node_clean :
    untouched (addr 527 :: rightWrites (middle (across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) 131) 263) (addr 263 + 16) := by
  unfold untouched
  decide +kernel

#print axioms pair263_node_clean
end Alias29.U2752.HT3.Launch.Group
