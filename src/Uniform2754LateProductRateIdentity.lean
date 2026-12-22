import Uniform2754LateProductRateColumns
import Uniform2754LateProductRateSound

namespace Uniform2754.LateProduct.Fast

theorem cache_fixed {u b e l t : ℕ} {i o : Bool}
    (active : (u=64 ∧ b=0 ∧ i=false ∧ e+l=0) ∨
      ((u=16 ∨ u=32 ∨ u=64) ∧ b=1 ∧ i=false) ∨ (u=64 ∧ b=2))
    (h : e+l ≤ 28) (ht : t < 3) :
    cache u b e l i o t = fixedRate u b e l i o t :=
  Box.certified Box.colZ0 Box.allChecked active h ht

#print axioms cache_fixed
end Uniform2754.LateProduct.Fast
