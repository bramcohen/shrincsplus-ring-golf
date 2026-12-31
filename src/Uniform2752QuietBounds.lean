import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Uniform2752QuietNear
import Uniform2752QuietUnroll
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem Dsol_apply (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (n r : ℕ) :
  Dsol bits I D0 n r =
   Ui (seg bits 0 n) D0 r + ∑ i ∈ range n, Ui (seg bits (i + 1) (n - 1 - i)) (I i) r := by
 have h := congrFun (Dsol_unroll bits I D0 n) r
 exact h
#print axioms Dsol_apply
end Short2755.Primary.RootGame.Alias29.Reentry
