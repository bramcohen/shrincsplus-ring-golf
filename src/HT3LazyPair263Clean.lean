import HT3LazyPair263StartClean
import HT3LazyPair263NodeClean
import HT3LazyPair263CallerClean

/-! Statement and proofs; built by the lead before landing.

The three words that the pair at frame 263 reads are untouched by the writes of the right subtree of frame 131. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem pair263_clean :
    untouched (addr 527 :: rightWrites (middle (across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) 131) 263) (addr 263 + 0) ∧
    untouched (addr 527 :: rightWrites (middle (across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) 131) 263) (addr 263 + 16) ∧
    untouched (addr 527 :: rightWrites (middle (across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) 131) 263) (addr 131 + 8) :=
  ⟨pair263_start_clean, pair263_node_clean, pair263_caller_clean⟩

#print axioms pair263_clean
end Alias29.U2752.HT3.Launch.Group
