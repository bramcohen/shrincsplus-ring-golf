import Uniform2754HighSourceOrderedEventOrdSourceAdditive

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

theorem discount_step (D p y u : Nat) (hd : 0 < D) (hu : D-p ≤ u) :
    D-(p+y) ≤ u*(D-y)/D := by
  by_cases h : D ≤ p+y
  · rw [Nat.sub_eq_zero_of_le h]
    exact Nat.zero_le _
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_trans _ (Nat.mul_le_mul_right (D-y) hu)
  have hy : D-(p+y)+y = D-p := by omega
  have he : D-y+y = D := by omega
  rw [← hy,Nat.add_mul]
  have hl := Nat.mul_le_mul_right y (show D-(p+y) ≤ D-y by omega)
  rw [Nat.mul_comm (D-y)] at hl
  calc
    _ = (D-(p+y))*(D-y+y) := congrArg ((D-(p+y)) * ·) he.symm
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_left hl _

namespace Plans
variable {charges : Nat} (plans : Plans charges) (sites : Nat → Site)

theorem discount (g j m : Nat) (hm : m ≤ 8) (hj : j < 26) :
    additive plans sites g j m ≤ unpaid plans sites g j m := by
  rw [additive_eq _ _ _ _ _ hm hj]
  induction m with
  | zero => simp [unpaid,acc]
  | succ m ih =>
    rw [acc,unpaid]
    exact discount_step _ _ _ _ (by decide) (ih (by omega))

#print axioms discount
end Plans
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
