import Uniform2752WalkGuardSlots

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.1 of the note Uniform2754WorkerThreeWalkGuard: the entries of a new state with
`k + i ≤ 9` are `read` from the fee bank `R`, and each fee slot is read at most once, so their sum
is at most the sum over the valid rows `o` with `l ≤ 9` of all the `width l = 2 l + 2` slots of
the row (`read_sum_le`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem read_sum_le (q : Nat) (R : Bank) :
    ∑ x ∈ (entriesAt q).filter (fun x => x.1 + x.2.1 ≤ 9),
        read R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 ≤
      ∑ o ∈ rowsAt q, (if o.1 ≤ 9 then
        ∑ j ∈ range (2 * o.1 + 2),
          WarmCore.Bits.part 1024 (R o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2) j else 0) := by
  refine Nat.le_trans (slots_le q R) ?_
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro o ho
  have hoq : o.1 ≤ q := by
    simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ho
    omega
  by_cases h9 : o.1 ≤ 9
  · rw [if_pos h9, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · rw [if_neg h9]
    refine Nat.le_trans (Nat.le_of_eq (Finset.sum_eq_zero ?_)) (Nat.zero_le _)
    intro j _
    try dsimp only
    rw [if_neg (by omega)]

#print axioms read_sum_le
end WarmCore.Intake.Light
