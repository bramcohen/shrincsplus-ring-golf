import Uniform2754OrdinaryHistoryPermanent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y Z : Type} {i j k : ℕ}

/-- B,C,D are individual unpaid requests after any extra distinguished
reservation is removed. Each subset price already includes all injections
of the three source labels into that particular subset of requests. -/
theorem windows (B : Finset X) (C : Finset Y) (D : Finset Z)
    (a c lag : ℕ) (w : ℚ) (price : Finset X → Finset Y → Finset Z → ℚ)
    (upper : ∀ x ∈ B.powersetCard i, ∀ y ∈ C.powersetCard j, ∀ z ∈ D.powersetCard k,
      price x y z ≤ w * ((top a c (calendarSlots lag i j k) : ℚ) / 2048^(i+j+k))) :
    (∑ x ∈ B.powersetCard i, ∑ y ∈ C.powersetCard j, ∑ z ∈ D.powersetCard k, price x y z) ≤
      w * B.card.descFactorial i * C.card.descFactorial j * D.card.descFactorial k *
        coefficient a c lag i j k := by
  apply le_trans (sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum (upper x hx y hy))
  simp only [sum_const,nsmul_eq_mul,card_powersetCard,coefficient,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  <;> ring

/-- One ordered extra reservation and then an unordered subset. The
distinguished position contributes to the falling factorial only. -/
theorem reserve [DecidableEq X] (B : Finset X) (i : ℕ) :
    (∑ x ∈ B, ((B.erase x).powersetCard i).card) * i.factorial =
      B.card.descFactorial (i+1) := by
  have e (x : X) (hx : x ∈ B) :
      ((B.erase x).powersetCard i).card = (B.card-1).choose i := by
    rw [card_powersetCard,card_erase_of_mem hx]
  rw [sum_congr rfl e,sum_const,smul_eq_mul]
  generalize B.card = n
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_descFactorial_succ,Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.add_one_sub_one]
    ring

#print axioms windows
#print axioms reserve
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
