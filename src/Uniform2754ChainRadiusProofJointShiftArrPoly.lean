import Uniform2754ChainRadiusProofJointShiftAge
import Mathlib.Algebra.Polynomial.Eval.Degree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Contacts Paths Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

def arrivalPoly (w : Window) (u b q : ℕ) : Polynomial ℕ :=
  let part := fun a t => 1 + C (rateUnit u b false a t) * Polynomial.X + C (rateUnit u b true a t) * Polynomial.X^(q+1)
  let extra := 1 + C (num u b) * Polynomial.X + C (num u b) * Polynomial.X^(q+1)
  blockProduct (erased w) q 1 1 (fun c => part 2 (trim w 2 c)) (fun c => part 3 (trim w 3 c)) extra

theorem arrivalEval (w : Window) (u b q R : ℕ) :
    (arrivalPoly w u b q).eval R = integerBlock w u b q R (R^(q+1)) := by
  simp only [arrivalPoly,integerBlock,blockProduct,palette,eval_mul,eval_add,eval_pow,eval_C,
    eval_X,eval_one]

theorem readEval (P : Polynomial ℕ) (R r : ℕ) (big : P.eval 1 < R) :
    _root_.Alias29.Radix.unpack R (P.eval R) r = P.coeff r := by
  let L := P.natDegree+r+1
  have h (x : ℕ) : P.eval x = poly L x P.coeff := by
    exact eval_eq_sum_range' (p:=P) (n:=L) (by unfold L;omega) x
  rw [h] at big ⊢
  exact polyExtract big (by unfold L;omega)

theorem arrivalRead (w : Window) (u b q r : ℕ) :
    _root_.Alias29.Radix.unpack (capBase w u b q) (capCode w u b q) r =
      (arrivalPoly w u b q).coeff r := by
  unfold capCode
  rw [←arrivalEval]
  exact readEval _ _ _ (by simp [arrivalEval,capBase])
#print axioms arrivalRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
