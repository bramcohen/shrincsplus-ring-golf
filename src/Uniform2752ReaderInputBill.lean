import Uniform2752ReaderFee

/-! Split actual input hits according to the charged row. This gives
the pointwise count for reader_pay. The cost of opportunities on the
right is a separate quantity, before averaging over assignments. -/
namespace Uniform2754.Compiler.Tape.ReaderService.InputBill
open Finset Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Outer.Joint.ExtMeterB.Seed (ind First J)
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

def low (b : Bid) : Prop := b.lowFee ≠ 0
def mid (b : Bid) : Prop := b.middleLive = true
def high (b : Bid) : Prop := b.highFee ≠ 0
def billed (b : Bid) := low b ∨ mid b ∨ high b

def unitCost (b : Bid) :=
  b.lowFee + (if mid b then middlePrice else 0) + b.highFee

private theorem rows (j : Fin 14) :
    (j = 2 ∨ j = 7 ∨ j = 8 → j ≠ 1 ∧ ¬(j = 9 ∨ j = 10)) ∧
    (j = 1 → ¬(j = 9 ∨ j = 10)) := by
  revert j
  decide +kernel

theorem split_bid (b : Bid) :
    ind (billed b) = ind (low b) + ind (mid b) + ind (high b) := by
  have L (e : low b) : b.row = 2 ∨ b.row = 7 ∨ b.row = 8 := by
    by_contra h
    apply e
    unfold Bid.lowFee
    rw [if_neg h]
  have M (e : mid b) : b.row = 1 := by
    simp [mid, Bid.middleLive] at e
    exact e.2
  have H (e : high b) : b.row = 9 ∨ b.row = 10 := by
    by_contra h
    apply e
    unfold Bid.highFee
    rw [if_neg h]
  unfold billed
  by_cases l : low b
  · obtain ⟨nm,nh⟩ := (rows b.row).1 (L l)
    simp [ind, l, show ¬ mid b from fun e => nm (M e),
      show ¬ high b from fun e => nh (H e)]
  by_cases m : mid b
  · have nh := (rows b.row).2 (M m)
    simp [ind,l,m,show ¬ high b from fun e => nh (H e)]
  simp [ind,l,m]

variable {n : ℕ} (b : Fin n → Bid) (hit : ℕ → Prop)

def count (part : Bid → Prop) := ∑ i : Fin n, ind (hit i.val ∧ part (b i))

theorem count_eq (price : ∀ i : Fin n, hit i.val → billed (b i)) :
    (∑ i : Fin n, ind (hit i.val)) =
      count b hit low + count b hit mid + count b hit high := by
  unfold count
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : hit i.val
  · simp only [h, true_and]
    have e := split_bid (b i)
    rw [iff_true_intro (price i h)] at e
    exact e
  · simp [h, ind]

theorem cover (price : ∀ i : Fin n, hit i.val → billed (b i)) :
    ind (∃ i < n, hit i) ≤ count b hit low + count b hit mid + count b hit high := by
  rw [← count_eq b hit price]
  have nn (i : Fin n) : 0 ≤ ind (hit i.val) := by unfold ind; split <;> norm_num
  by_cases h : ∃ i < n, hit i
  · obtain ⟨i,hi,w⟩ := h
    have e := single_le_sum (f := fun j : Fin n => ind (hit j.val))
      (fun j _ => nn j) (mem_univ (⟨i,hi⟩ : Fin n))
    simpa [ind, w, show ∃ i < n, hit i from ⟨i,hi,w⟩] using e
  · simp only [ind, if_neg h]
    exact sum_nonneg fun i _ => nn i

theorem costs {sz : ShrincsGolf.Sizes} {K : Type} (v : Fin n → Snapshot sz K) :
    pathFee v b = floorQ * (J v : ℚ) + (∑ i, unitCost (b i)) +
      floorQ * countAt (fun i => IsPad (v i)) := by
  unfold pathFee
  have eq : middlePrice * (countAt (fun i => (b i).middleLive = true) : ℚ) =
      ∑ i, if mid (b i) then middlePrice else 0 := by
    rw [count_price]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : mid (b i)
    · rw [if_pos (show (b i).middleLive = true from h), if_pos h]
    · rw [if_neg (show (b i).middleLive ≠ true from h), if_neg h]
  rw [eq]
  simp only [unitCost, sum_add_distrib, add_assoc]

end
end Uniform2754.Compiler.Tape.ReaderService.InputBill
