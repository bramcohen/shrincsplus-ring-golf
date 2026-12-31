import Alias29MessageWords
import Alias29ColumnOpponent
import Alias29PkMath
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open Counter92 (Salt)
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
def frame (q : Query) :=
 if h : ∃ p : Salt × Message, msg p.1 p.2 = q then some h.choose else none
end
end Short2755.Primary.RootGame.Alias29.External.Projection
