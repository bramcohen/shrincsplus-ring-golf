import Uniform2754LightNumericAgreement

/-! UNTESTED. No equality is needed outside loads 3 through 28.
The first load visits 21 cells and each later load visits 24. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightCost Uniform2754.LightRowPlan

theorem Agree.cap_eq {q : Nat} {A B : Inputs} (ok : Agree q A B) (P : Packed) :
    cap q (rows P q A) = cap q (rows P q B) := by
  have same : total q (rows P q A) = total q (rows P q B) := by
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have lt := List.mem_range.mp hj
    apply ok.row
    by_cases first : q = 3
    · rw [if_pos first] at lt ⊢
      omega
    · rw [if_neg first] at lt ⊢
      omega
  rw [cap, cap, same]

private theorem sum_same (f g : Nat → Nat) (n : Nat) (same : ∀ j < n, f j = g j) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, sumTo, ih (fun j hj => same j (by omega)), same n (by omega)]

theorem budget_agree (P : Packed) (A B : Nat → Inputs)
    (ok : ∀ q, 3 ≤ q → q ≤ 28 → Agree q (A q) (B q)) :
    budget P A = budget P B := by
  have rest : sumTo (fun j => cap (3+j+1) (rows P (3+j+1) (A (3+j+1)))) 25 =
      sumTo (fun j => cap (3+j+1) (rows P (3+j+1) (B (3+j+1)))) 25 := by
    apply sum_same
    intro j hj
    exact (ok (3+j+1) (by omega) (by omega)).cap_eq P
  unfold budget check
  rw [(ok 3 (by decide) (by decide)).cap_eq P, rest]

#print axioms budget_agree
end Uniform2754.LightNumericBill
