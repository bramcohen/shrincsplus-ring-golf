import Alias29ColumnMatch
import Alias29ColumnEarly
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 140000
set_option maxRecDepth 2900

theorem three (h : Hash) (sk : SecretKey) :
    3 ≤ calls h (machinePrograms candidate .keygen sk) := by
  obtain ⟨hp,sp,m⟩ := init sk
  obtain ⟨⟨_,a⟩,pc,e,i,j,l⟩ := beginRun _ hp sp m
  obtain ⟨⟨_,b⟩,ready⟩ := firstRun _ pc e i j l
  refine le_trans ?_ (matchRun h candidate .keygen sk).symm.le
  have eq : CYCLE_LIMIT = (CYCLE_LIMIT-96)+15+40+41 := by decide
  conv_rhs => arg 2; arg 2; rw [eq]
  exact early _ _ _ _ _ a b ready h _
#print axioms three
end Alias29.Images.KeyFloor

namespace Short2755.Primary.RootGame.Alias29.External
open _root_.Alias29.Images _root_.Alias29.Contest ShrincsGolf OracleComp
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
include L in
theorem Ledger.direct
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Audit (machinePrograms candidate) player Q)) :
    candidate.Security := by
  apply L.audited (machinePrograms candidate) _ _ KeyFloor.three red
  · intro h p input
    rw [machinePrograms,evalWithAnswerFn_map]
  · intro h p input
    rw [machinePrograms,calls_map]
#print axioms Ledger.direct
end Short2755.Primary.RootGame.Alias29.External
