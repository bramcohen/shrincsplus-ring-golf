import Uniform2754OutsideTripleReturnSparse
import Uniform2754OutsideTripleReturn
import Uniform2754OrdinaryHistoryCarrier
import Uniform2754OrdinaryHistoryProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
def marginal (k : Fin 3) (t : ℕ) : ℚ :=
 (ceiling (Event.width k * 2^t) : ℚ) / ((Event.width k:ℚ) * 2^t)
private theorem normalize (u e q r : ℚ) (hn : e ≠ 0) :
  (q*e/r)/(u*e) = q/(u*r) := by
 rw [div_div, show r*(u*e)=u*r*e by ring,
  mul_div_mul_right _ _ hn]
theorem marginal_eq (k : Fin 3) (t : ℕ) :
  siteBudget k t / (Fintype.card Ticket : ℚ) = marginal k t := by
 have pos : (Fintype.card Ticket : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
 have ne : free k ≠ 0 := by
  intro e
  rw [free_count k,e,mul_zero] at pos
  exact pos rfl
 rw [free_count k,siteBudget,marginal]
 exact normalize _ _ _ _ ne
variable {n : ℕ}
#print axioms marginal_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
