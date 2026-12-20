import Uniform2754IncompletePrefixFalling
import Uniform2754IncompletePrefixMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem

theorem fallingStep (n r : ℕ) :
    falling n (r+1) = ((n-r : ℕ) : ℚ)/2048 * falling n r := by
  rw [falling,falling,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
  ring

namespace Ledger
variable (D : Ledger q)

theorem pad (d r : ℕ) : falling (q-d) r * D.moment d ≤ D.moment (d+r) := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    rw [fallingStep,mul_assoc,Nat.sub_sub,←Nat.add_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
    by_cases high : d+r ≤ q
    · exact D.extend high
    rw [Nat.sub_eq_zero_of_le (by omega : q ≤ d+r),Nat.cast_zero,zero_div,zero_mul]
    exact D.momentNN _

#print axioms pad
end Ledger
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
