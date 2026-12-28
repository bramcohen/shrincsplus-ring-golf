import Uniform2752LargeCut
import Uniform2754ChainPhysicalInvoiceSplit

/-! Statement and proofs; built by the lead before landing.

InteriorFold plan §2 (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md), the first bookkeeping
lemma. `interiorD k n` is the event `D` of the plan, a first unresolved date `j` with `1 ≤ j ≤ 27`
(`deepAt j`). The joint interior cost of the exact rows is the weighted probability of `D` over the
pairs `k : Fin 3`, `4 ≤ q ≤ 28`:

`totalCost exactRows = ∑ k, ∑ i : Fin 28, [4 ≤ i+1] 10^6 · weightW k (i+1) · prob (i+1) (interiorD k (i+1))`

(`totalCost_eq`), and in ticks `T = 2^20`, `T · totalCost exactRows = ∑ W(k,q) · prob q D` with
`W(k,q) = T · 10^6 · weightW k q` (`ticks_eq`). The restricted sum of the disjoint indicators
(`firstUnique`) is the indicator of `D` (`interior_ind`). No hypotheses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- The event `D` of the plan: a first unresolved date in `1, …, 27`. -/
def interiorD (k : Fin 3) (n : ℕ) : Bucket n → Ticket → Prop :=
  fun a r => ∃ j, 1 ≤ j ∧ j ≤ 27 ∧ deepAt j k n a r

theorem interior_ind (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket) :
    ∑ j : Fin 44, (if Ordinary2754.Triple.inRange j then Masks.ind (deepAt j.val k n a r) else 0) =
      Masks.ind (interiorD k n a r) := by
  by_cases h : interiorD k n a r
  · obtain ⟨i, h1, h2, hi⟩ := h
    rw [sum_eq_single (⟨i, hi.2.1⟩ : Fin 44)]
    · rw [if_pos ⟨h1, h2⟩]
      show Masks.ind (deepAt i k n a r) = _
      unfold Masks.ind
      rw [if_pos hi, if_pos ⟨i, h1, h2, hi⟩]
    · intro j _ ne
      split_ifs with hj
      · exact if_neg (fun e => ne (Fin.ext (firstUnique _ _ e.2 hi.2)))
      · rfl
    · exact fun e => False.elim (e (mem_univ _))
  · rw [show Masks.ind (interiorD k n a r) = 0 from if_neg h]
    refine sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · exact if_neg fun e => h ⟨j.val, hj.1, hj.2, e⟩
    · rfl

theorem prob_false (n : ℕ) :
    avg (fun _ : Bucket n => avg (fun _ : Ticket => Masks.ind False)) = 0 := by
  have e : ∀ {A : Type} [Fintype A], avg (fun _ : A => (0 : ℚ)) = 0 := by
    intro A _; unfold avg; rw [sum_const_zero, zero_div]
  rw [show (fun r : Ticket => Masks.ind False) = fun _ => (0 : ℚ) from funext fun _ => if_neg id, e]
  exact e

theorem occurrence_eq (j : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (deepAt j) k n = Load.unitCap k * prob n (deepAt j k n) := by
  unfold occurrenceCost prob
  exact avg_mul _ _

theorem served_sum (k : Fin 3) (i : Fin 28) :
    ∑ j : Fin 44, Ordinary2754.Triple.Repair.Lag.served
        Ordinary2754.Triple.Repair.Lag.Physical.exactRows j k i =
      if 4 ≤ i.val + 1 then Load.unitCap k * prob (i.val+1) (interiorD k (i.val+1)) else 0 := by
  unfold Ordinary2754.Triple.Repair.Lag.served Ordinary2754.Triple.Repair.Lag.Physical.exactRows
  by_cases hq : 4 ≤ i.val + 1
  · simp only [hq, and_true, if_true]
    have e : ∀ j : Fin 44, (if Ordinary2754.Triple.inRange j then
        occurrenceCost (deepAt j.val) k (i.val+1) else 0) =
        Load.unitCap k * prob (i.val+1) (fun a r =>
          (Ordinary2754.Triple.inRange j) ∧ deepAt j.val k (i.val+1) a r) := by
      intro j
      by_cases hj : Ordinary2754.Triple.inRange j
      · rw [if_pos hj, occurrence_eq]
        simp only [hj, true_and]
      · rw [if_neg hj]
        unfold prob
        simp only [hj, false_and]
        rw [prob_false]
        ring
    rw [sum_congr rfl fun j _ => e j, ← mul_sum, ← prob_sum]
    refine congrArg (fun t => Load.unitCap k * t) ?_
    unfold prob
    refine congrArg avg (funext fun a => congrArg avg (funext fun r => ?_))
    rw [← interior_ind]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : Ordinary2754.Triple.inRange j
    · simp only [hj, true_and, if_true]
    · simp only [hj, false_and, if_false]
      exact if_neg id
  · simp only [hq, and_false, if_false, sum_const_zero]

theorem cost_eq (i : Fin 28) :
    Ordinary2754.Triple.Repair.Lag.cost Ordinary2754.Triple.Repair.Lag.Physical.exactRows i =
      ∑ k : Fin 3, (if 4 ≤ i.val + 1 then
        10^6 * weightW k (i.val+1) * prob (i.val+1) (interiorD k (i.val+1)) else 0) := by
  unfold Ordinary2754.Triple.Repair.Lag.cost
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, served_sum]
  unfold Load.commonPrice weightW
  split_ifs <;> ring

/-- §2: the joint interior cost as the weighted probability of `D`. -/
theorem totalCost_eq :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
        Ordinary2754.Triple.Repair.Lag.Physical.exactRows =
      ∑ k : Fin 3, ∑ i : Fin 28, (if 4 ≤ i.val + 1 then
        10^6 * weightW k (i.val+1) * prob (i.val+1) (interiorD k (i.val+1)) else 0) := by
  unfold Ordinary2754.Triple.Repair.Lag.Physical.totalCost
  simp_rw [cost_eq]
  exact sum_comm

/-- §2 in ticks `T = 2^20`: `T · totalCost exactRows = ∑ W(k,q) · prob q D`. -/
theorem ticks_eq :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
        Ordinary2754.Triple.Repair.Lag.Physical.exactRows =
      ∑ k : Fin 3, ∑ i : Fin 28, (if 4 ≤ i.val + 1 then
        (2^20 * 10^6 * weightW k (i.val+1)) * prob (i.val+1) (interiorD k (i.val+1)) else 0) := by
  rw [totalCost_eq, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

#print axioms interior_ind
#print axioms served_sum
#print axioms totalCost_eq
#print axioms ticks_eq

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
