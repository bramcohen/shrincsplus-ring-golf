import VerificationStages
namespace Alias29.U2752.RankTests
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open VerifyPlan (candidate fallback)
def scaled (p : VerifyPlan) (i : Fin 4) : Word := BitVec.ofNat 64 (8 * p.digits i)
def clip (x6 : Word) := (x6 ||| 40#64) == x6
theorem clip_test : ∀ i : Fin 4,
 clip (scaled candidate i) = decide (i = 3) ∧
 clip (scaled fallback i) = decide (i = 3) := by decide +kernel
#print axioms clip_test
end Alias29.U2752.RankTests
