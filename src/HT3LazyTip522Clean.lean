import HT3LazyTip522StartClean
import HT3LazyTip522NodeClean
import HT3LazyDown261LimitWord

/-! Statement and proofs; built by the lead before landing.

The three words that the tip at frame 522 reads are untouched by the middle writes of the upper writes at frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem tip522_clean :
    untouched (middle upperWrites 130) (addr 522 + 0) ∧
    untouched (middle upperWrites 130) (addr 522 + 16) ∧
    untouched (middle upperWrites 130) (addr 261 + 8) :=
  ⟨tip522_start_clean, tip522_node_clean, down261_limit_clean⟩

#print axioms tip522_clean
end Alias29.U2752.HT3.Launch.Group
