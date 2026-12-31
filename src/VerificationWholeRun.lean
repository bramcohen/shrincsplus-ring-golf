import Verification2752
import VerificationBlockCount
import VerificationSegment
import ExecuteUnfinished
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind hQuery)
variable {s : Submission} {p : VerifyPlan} {o : Nat}
def verifyCycles (p : VerifyPlan) (ordinary : Nat) :=
 ordinary + ORACLE_QUERY_RISCV_CYCLES * p.blocks
theorem cycle_room {p : VerifyPlan} (h : p.blocks = 2257) (o : Nat) :
  verifyCycles p o ≤ size.signature * VERIFICATION_CYCLES_PER_BYTE ↔ o ≤ 256990 := by
 rw [verifyCycles, h]
 change o + 293410 ≤ 550400 ↔ _
 omega
#print axioms cycle_room
end Alias29.U2752
