import Uniform2754FinalRetry
import ShortChanceRPow
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
variable {f : Failures} (h : usable f) (t : Carry)

/-! UNTESTED. The same per-request and batch bounds at the shorter fuel 2^25, with the same allowance and the same
retry index: `R^(2^25) ≤ 1/2^395` (`RetryBudget.R_pow_short`) replaces the fuel 2^26 bound. The fuel 2^26 results
are left unchanged. -/

/-- UNTESTED. Tries at fuel 2^25. -/
def triesShort := prob h t (2^25) (f.top,∅) 26

/-- UNTESTED. One request at fuel 2^25. -/
theorem onceShort : 1 - triesShort h t ≤ 1/2^272 := by
  have l := lower h t (2^25) (f.top,∅) 26 21 (by
    have := h.2.2.2;dsimp;omega)
  refine (sub_le_comm.mp l).trans ?_
  rw [allowance]
  exact (add_le_add RetryBudget.R_pow_short le_rfl).trans (by decide +kernel)

/-- UNTESTED. At most 2^41 requests at fuel 2^25. -/
theorem repeatedShort (n : ℕ) (hn : n ≤ 2^41) :
    1-(triesShort h t)^n ≤ 1/2^231 := by
  have hp : 0 ≤ triesShort h t := nonnegative _ _ _ _ _
  have b := one_add_mul_le_pow (show -2 ≤ triesShort h t-1 by linarith only [hp]) n
  rw [show 1+(triesShort h t-1) = triesShort h t by ring] at b
  have z : (n : ℚ) ≤ 2^41 := by exact_mod_cast hn
  have c := mul_le_mul_of_nonneg_left (onceShort h t) (Nat.cast_nonneg (α := ℚ) n)
  linarith only [z,c,b]
#print axioms onceShort
#print axioms repeatedShort
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
