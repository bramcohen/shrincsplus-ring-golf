import Uniform2754HighSourceOrderedEventOrdSourceCarry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

theorem shift_acc (f : Nat → Nat) (m k : Nat)
    (h : ∀ j < k, acc (fun i => field (f i) 98 j) m < 2^98) :
    acc f m / 2^(98*k) = acc (fun i => f i / 2^(98*k)) m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self _)
    simp only [field,Nat.shiftRight_eq_div_pow] at hk
    have he := (acc_div_mod (fun i => f i / 2^(98*k)) m (2^98) hk).1
    simp only [Nat.mul_succ 98 k,Nat.pow_add 2 (98*k) 98,← Nat.div_div_eq_div_mul]
    rw [ih (fun j hj => h j (by omega))]
    exact he

theorem acc_field (f : Nat → Nat) (m k : Nat)
    (h : ∀ j ≤ k, acc (fun i => field (f i) 98 j) m < 2^98) :
    field (acc f m) 98 k = acc (fun i => field (f i) 98 k) m := by
  rw [field,Nat.shiftRight_eq_div_pow,shift_acc f m k (fun j hj => h j (Nat.le_of_lt hj))]
  have hk := h k (Nat.le_refl k)
  simp only [field,Nat.shiftRight_eq_div_pow] at hk ⊢
  exact (acc_div_mod _ _ _ hk).2

#print axioms acc_field
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
