import Uniform2754LightLoadReceipts

/-! UNTESTED. Allocate an upper bound independently to each stage and
width. Round once per load, after combining all the bounds. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan

private theorem sum_map_le (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ j ∈ xs, f j ≤ g j) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem receipt_le_of_rows (P : Packed) (q : Nat) (v : Payload) (limits : Rows) (c : Nat)
    (each : ∀ b, b < (if q = 3 then 7 else 8) → ∀ i,
      rows P q (fixedBill q v) b i ≤ limits b i)
    (room : total q limits ≤ c * 10^6) :
    receipt P q v ≤ c := by
  apply (cap_le q _ c).mpr
  refine Nat.le_trans ?_ room
  unfold total
  apply sum_map_le
  intro j hj
  have lt := List.mem_range.mp hj
  apply each
  by_cases first : q = 3
  · rw [if_pos first] at lt ⊢
    omega
  · rw [if_neg first] at lt ⊢
    omega

#print axioms receipt_le_of_rows
end Uniform2754.LightNumericBill
