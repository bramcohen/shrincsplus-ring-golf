import Uniform2754HighSourceOrderedEventOrdBillProfile

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

def Cases (P : Nat → Prop) (i n : Nat) := ∀ j, i ≤ j → j < i+n → P j

theorem one {P : Nat → Prop} {i : Nat} (h : P i) : Cases P i 1 := by
  intro j hl hu
  have hj : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hu) hl
  rw [hj]
  exact h

theorem both {P : Nat → Prop} {i n m : Nat} (a : Cases P i n) (b : Cases P (i+n) m) :
    Cases P i (n+m) := by
  intro j hl hu
  by_cases hj : j < i+n
  · exact a j hl hj
  rw [←Nat.add_assoc] at hu
  exact b j (Nat.le_of_not_lt hj) hu

theorem casesOf {P : Nat → Prop} {n : Nat} (h : Cases P 0 n) :
    ∀ i, i < n → P i := by
  intro i hi
  exact h i (Nat.zero_le _) (by rw [Nat.zero_add]; exact hi)

#print axioms casesOf
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill
