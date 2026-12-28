import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The child link word of the installed frame 32, at the frame plus 16, is untouched across the parent writes of frame 130, the pair writes of frame 261, the middle writes, the cross writes of frame 65, the group writes of frame 131 and the parent writes of frame 65. -/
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

theorem join32_node_clean :
    untouched (parentWrites 65 ++ (groupWrites 131 ++ across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)) (addr 32 + 16) := by
  unfold untouched
  decide +kernel

#print axioms join32_node_clean
end Alias29.U2752.HT3.Launch.Group
