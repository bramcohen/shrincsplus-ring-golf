import Uniform2754LightInitialDigit
import Uniform2754LightStripDigits

/-! UNTESTED. Stage one `initialCell` reads the ordinary labels only through the root slice `fun a => d.ordinary 1 x 0 0 a 0 0`. The public
projection `rootSlice` is isolated and `initialDigit` is shown to depend on the root only through it, without importing the large trace. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The root slice of the ordinary labels that stage one reads at column `x`. -/
def rootSlice (d : StripInputs) (x : Nat) : Nat → Nat := fun a => d.ordinary 1 x 0 0 a 0 0

/-- UNTESTED. `initialDigit` depends on the root only pointwise. -/
theorem initialDigit_root_eq (q k x : Nat) (root root' : Nat → Nat) (r : Nat) (T : Counts) (y a c n e : Nat)
    (h : root a = root' a) :
    initialDigit q k x root r T y a c n e = initialDigit q k x root' r T y a c n e := by
  unfold initialDigit
  rw [h]

/-- UNTESTED. Inputs with the same root slice give the same stage one digit. -/
theorem initialDigit_rootSlice_eq (q k x : Nat) (d d' : StripInputs) (r : Nat) (T : Counts) (y a c n e : Nat)
    (h : rootSlice d x a = rootSlice d' x a) :
    initialDigit q k x (rootSlice d x) r T y a c n e = initialDigit q k x (rootSlice d' x) r T y a c n e :=
  initialDigit_root_eq q k x _ _ r T y a c n e h

#print axioms initialDigit_root_eq
#print axioms initialDigit_rootSlice_eq

end Uniform2754.LightNumericBill
