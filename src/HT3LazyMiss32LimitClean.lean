import HT3LazyJoin32StartClean
import HT3LazyJoin65CallerClean

/-! Statement and proofs; built by the lead before landing.

The limit word of the installed frame 32, at the frame plus 8, is untouched across the parent write of frame 65, the group writes and the crossing of frame 130. -/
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

theorem miss32_limit_clean :
    untouched (parentWrites 65 ++ (groupWrites 131 ++ across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)) (addr 32 + 8) := by
  unfold untouched
  decide +kernel

#print axioms miss32_limit_clean
end Alias29.U2752.HT3.Launch.Group
