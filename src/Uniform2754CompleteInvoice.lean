import Uniform2754CompleteSizes

/-! Load and size accounting for complete covers outside the triple case.
The candidate row ceilings are in units of 2⁻²⁰ micro-G. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

namespace CompleteInvoice
def interiorLoad (i : Fin 25) : Fin 28 := ⟨i.val+3,by omega⟩

def completeTicks (i : Fin 25) : ℕ :=
  ([949,1831,3125,6035,17541,64111,219374,633145,1556586,3298739,6167140,10353414,15734168,21659335,27371260,32314299,35931592,37816142,37935237,36432768,33803809,29835493,25552472,21139815,16992134] : List ℕ)[i.val]!

def completeCap (i : Fin 25) : ℚ := (completeTicks i : ℚ)/2^20

theorem interiorCost (X : Quote) :
    totalCost X = ∑ i : Fin 25, cost X (interiorLoad i) := by
  unfold totalCost
  have inj : Set.InjOn interiorLoad ↑(univ : Finset (Fin 25)) := by
    intro a _ b _ eq
    have h := congrArg Fin.val eq
    simp only [interiorLoad] at h
    exact Fin.ext (Nat.add_right_cancel h)
  rw [← sum_image inj]
  symm
  refine sum_subset (subset_univ _) ?_
  intro i _ h
  have low : ¬ 4 ≤ i.val+1 := by
    intro hi
    apply h
    exact mem_image.mpr ⟨⟨i.val-3,by omega⟩,mem_univ _,Fin.ext (Nat.sub_add_cancel (by omega))⟩
  simp [cost,served,low]

theorem completeBudget : (∑ i,completeCap i) ≤ (Prices.targets exactRows).complete := by
  change _ ≤ (376549258:ℚ)/10^6
  norm_num [Fin.sum_univ_succ,completeCap,completeTicks]

abbrev Ticks := Fin 44 → Fin 3 → Fin 8 → ℕ

def charge (i : Fin 25) (j : Fin 44) (k : Fin 3) (m : Fin 8) :=
  10^6 * Load.commonPrice k (interiorLoad i) *
    occurrenceCost (Sizes.group j.val m) k ((interiorLoad i).val+1)

structure Paid (i : Fin 25) (ticks : Ticks) : Prop where
  cell : ∀ j, inRange j → ∀ k m, Sizes.possible j.val ((interiorLoad i).val+1) k m →
    charge i j k m ≤ (ticks j k m : ℚ)/2^20
  total : (∑ j, ∑ k, ∑ m, ticks j k m) ≤ completeTicks i

/-- No short cover can leave an unused label at load four, and a
larger cover would exceed the two extra positions. -/
theorem paidFour : Paid 0 (fun _ _ _ => 0) := by
  constructor
  · intro j _ k m h
    change Sizes.possible j.val 4 k m at h
    unfold Sizes.possible at h
    split at h <;> omega
  simp

theorem row {i : Fin 25} {ticks : Ticks} (h : Paid i ticks) :
    cost otherRows (interiorLoad i) ≤ completeCap i := by
  have total : ((∑ j, ∑ k, ∑ m, ticks j k m : ℕ) : ℚ)/2^20 ≤ completeCap i := by
    unfold completeCap
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.total) (by positivity)
  refine le_trans ?_ total
  push_cast
  simp only [cost, sum_div, sum_mul]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  unfold served
  split
  · rename_i hj
    have inside : interior j.val := ⟨hj.1.1, hj.1.2.trans (by decide)⟩
    rw [otherRows, Sizes.all, mul_sum, sum_mul]
    apply sum_le_sum
    intro m _
    by_cases hm : Sizes.possible j.val ((interiorLoad i).val+1) k m
    · rw [mul_comm _ (10^6 : ℚ), ← mul_assoc]
      exact h.cell j hj.1 k m hm
    rw [Sizes.absent inside (interiorLoad i).isLt hm, mul_zero, zero_mul]
    positivity
  rw [mul_zero,zero_mul]
  exact sum_nonneg fun _ _ => by positivity

theorem complete (h : ∀ i, ∃ ticks, Paid i ticks) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  rw [interiorCost]
  exact (sum_le_sum fun i _ => (h i).elim fun _ hi => row hi).trans completeBudget

#print axioms complete
end CompleteInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
