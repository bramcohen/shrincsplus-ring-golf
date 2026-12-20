import Uniform2754HighSourceOrderedEventOrdSourceSafe
import Uniform2754HighSourceOrderedEventOrdSourceDiscount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

def ceiling (y k : Nat) := (2^53-1)-field (y &&& payload) 98 k

namespace Plans
variable {charges : Nat} (plans : Plans charges) (sites : Nat → Site)

theorem subtotal_le (g b m : Nat) (hm : m ≤ 8) (k : Nat) (hk : k < 13) :
    field (subtotal plans sites g b m) 98 k ≤ 2^52 := by
  unfold subtotal
  rw [sum_stripe _ _ _ _ hm hk]
  exact Nat.le_trans (sum_field_lt _ _ _) (Nat.le_trans (Nat.mul_le_mul_right _ hm) (by decide))

theorem shared_bound (g j m y : Nat) (hm : m ≤ 8) (hj : j < 26)
    (hs : safe (subtotal plans sites g (j%2) m) y = true) :
    2^48-ceiling y (j/2) ≤ unpaid plans sites g j m := by
  apply Nat.le_trans _ (discount plans sites g j m hm hj)
  unfold additive
  apply Nat.sub_le_sub_left
  have he := safe_bound hs (subtotal_le plans sites g (j%2) m hm) (j/2) (by omega)
  unfold ceiling
  omega

#print axioms shared_bound
end Plans
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
