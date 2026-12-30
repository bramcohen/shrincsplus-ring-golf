import HT3LazyJoin130StartClean
import HT3LazyJoin130NodeClean
import HT3LazyJoin130CallerClean

/-! Statement and proofs; built by the lead before landing.

After the right pair of frame 261, the three frame words read by the join at frame 130 are all untouched. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem join130_frame_reads :
    untouched (pairWrites 261 ++ middle upperWrites 130) (addr 130 + 0) ∧
    untouched (pairWrites 261 ++ middle upperWrites 130) (addr 130 + 16) ∧
    untouched (pairWrites 261 ++ middle upperWrites 130) (addr 65 + 8) :=
  ⟨join130_start_clean, join130_node_clean, join130_caller_clean⟩

#print axioms join130_frame_reads
end Alias29.U2752.HT3.Launch.Group
