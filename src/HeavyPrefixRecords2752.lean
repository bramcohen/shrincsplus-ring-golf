import HeavyBasicDeduct2752
import Uniform2752LargeSweepRecords

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

variable {S L : Type} [Fintype L] [DecidableEq L]

structure PrefixRecord (S L X : Type) [Fintype L] where
  width : ℕ
  date : ℕ
  prev : S → L → Option X
  unique : ∀ s, distinct (prev s)
  next : S → L → S
  cost : S → L → ℚ
  allowed : S → Prop
  excluded : S → Finset L
  deduction : ℕ
  exits : S → L → ℚ
  exitCap : ℚ
  base : ℚ
  extra : X → ℚ
  hc : ∀ s l, 0 ≤ cost s l
  he : ∀ x, 0 ≤ extra x
  pos : 0 ≤ base
  hx : ∀ s l, 0 ≤ exits s l
  empty : ∀ s, ¬ allowed s → ∀ l, cost s l = 0
  forbidden : ∀ s, allowed s → ∀ l ∈ excluded s, cost s l = 0
  size : ∀ s, allowed s → deduction ≤ (excluded s).card
  total : ∀ s, allowed s → ∑ l, exits s l ≤ exitCap
  budget : max ((Fintype.card L : ℚ)/2048) (Fintype.card L * freshRate width date) +
    exitCap ≤ base + deduction/2048
  bound : ∀ s, allowed s → ∀ l ∉ excluded s, cost s l ≤
    labelBudget width date + exits s l + (prev s l).elim 0 extra

namespace PrefixRecord
variable (v : PrefixRecord S L X)

def masked (s : S) (l : L) : ℚ :=
  if l ∈ v.excluded s then 0 else labelBudget v.width v.date

theorem masked_nn (s : S) (l : L) : 0 ≤ v.masked s l := by
  unfold masked
  split
  · exact le_rfl
  · exact le_trans (by norm_num : (0:ℚ) ≤ 1/2048) (le_max_left _ _)

def record : Records S L X where
  prev := v.prev
  unique := v.unique
  next := v.next
  cost := v.cost
  basic s l := if v.allowed s then v.masked s l + v.exits s l else 0
  base := v.base
  extra := v.extra
  hc := v.hc
  he := v.he
  pos := v.pos
  hb s l := by
    split
    · exact add_nonneg (v.masked_nn s l) (v.hx s l)
    · exact le_rfl
  total s := by
    by_cases h : v.allowed s
    · simp only [if_pos h,sum_add_distrib]
      have le := basic_deduction v.width v.date (v.excluded s) (v.masked s)
        (fun l hl => if_pos hl) (fun l hl => (if_neg hl).le)
      have sub : (v.deduction : ℚ) ≤ (v.excluded s).card := by exact_mod_cast v.size s h
      linarith [v.budget,v.total s h]
    · simpa only [if_neg h,sum_const_zero] using v.pos

theorem record_bound (s : S) (l : L) : v.record.cost s l ≤
    v.record.basic s l + (v.record.prev s l).elim 0 v.record.extra := by
  have nn : 0 ≤ (v.record.prev s l).elim 0 v.record.extra := by
    cases v.record.prev s l with
    | none => exact le_rfl
    | some x => exact v.he x
  by_cases h : v.allowed s
  · by_cases hl : l ∈ v.excluded s
    · exact (v.forbidden s h l hl).le.trans (add_nonneg (v.record.hb s l) nn)
    · simpa only [record,if_pos h,masked,if_neg hl] using v.bound s h l hl
  · exact (v.empty s h l).le.trans (add_nonneg (v.record.hb s l) nn)

end PrefixRecord

#print axioms PrefixRecord.masked_nn
#print axioms PrefixRecord.record_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
