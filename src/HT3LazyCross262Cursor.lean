import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The cursor word of the installed frame 262, at the frame plus 24, is untouched across the parent writes of frame 130, the pair writes of frame 261, the middle writes and the frame 524 store. -/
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

theorem cross262_cursor :
    untouched (addr 524 :: across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) (addr 262 + 24) := by
  unfold untouched
  decide +kernel

#print axioms cross262_cursor
end Alias29.U2752.HT3.Launch.Group
