import Uniform2754HighSourceOrderedEventOrdSourceStripe
import Uniform2754HighSourceOrderedEventOrdSourceUnpaid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

namespace Plans
variable {charges : Nat} (plans : Plans charges) (sites : Nat → Site)

def vector (a : Site) (g : Nat) :=
  if g < a.age+10 then (selected plans a g).upper else 0

theorem field_vector (a : Site) (g j : Nat) :
    field (vector plans a g) 49 j = rowPrice plans a g j := by
  unfold vector rowPrice
  split
  · rfl
  simp [field,Nat.shiftRight_eq_div_pow]

def subtotal (g b m : Nat) := acc (fun i => stripe (vector plans (sites i) g) b) m

def additive (g j m : Nat) :=
  2^48 - field (subtotal plans sites g (j%2) m) 98 (j/2)

theorem additive_eq (g j m : Nat) (hm : m ≤ 8) (hj : j < 26) :
    additive plans sites g j m =
      2^48 - acc (fun i => rowPrice plans (sites i) g j) m := by
  unfold additive subtotal
  rw [sum_stripe _ _ _ _ hm (by omega),Nat.div_add_mod]
  simp only [field_vector]

#print axioms additive_eq
end Plans
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
