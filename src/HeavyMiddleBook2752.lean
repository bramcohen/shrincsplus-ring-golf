import HeavyMiddleExit2752

/-! The only changed interval in RetainedContact2752 §9 is (3,5].
Use a single unchanged remainder for both directed comparisons. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace MiddleBook

abbrev Tariff := Fin 3 → ℕ → Bool → ℕ → ℚ

def extra (k : Fin 3) (q : ℕ) := decide (k = 1 ∧ q = 29)

def total (P : Tariff) (k : Fin 3) (q : ℕ) (b : Bool) :=
  ∑ e ∈ endpoints false b, P k q b e

def row (P : Tariff) : Row := fun k q => total P k q (extra k q)

def unchanged := (endpoints false false).erase 5

theorem old_total (P : Tariff) :
    total P 1 29 false = (∑ e ∈ unchanged, P 1 29 false e) + P 1 29 false 5 := by
  exact (sum_erase_add _ _ (by decide +kernel : 5 ∈ endpoints false false)).symm

theorem new_total (P : Tariff) :
    total P 1 29 true =
      (∑ e ∈ unchanged, P 1 29 true e) + (P 1 29 true 4 + P 1 29 true 5) := by
  unfold total
  rw [show endpoints false true = insert 4 (insert 5 unchanged) by decide +kernel,
    sum_insert (by decide +kernel),sum_insert (by decide +kernel)]
  ring

structure Bounds (P : Tariff) : Prop where
  original : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    total P k (i+1) false ≤ middleOriginal k (i+1)
  other : ∀ e ∈ unchanged, P 1 29 true e ≤ P 1 29 false e
  old5 : 106434115835/10^6 ≤ P 1 29 false 5
  new4 : P 1 29 true 4 ≤ 62654442015/10^6
  new5 : P 1 29 true 5 ≤ 14320388608/10^6

theorem change_bound {P : Tariff} (b : Bounds P) : MiddleChange (row P) := by
  constructor
  · intro k i hi hl hq out
    simpa [row,extra,out] using b.original k i hi hl hq
  · refine ⟨∑ e ∈ unchanged, P 1 29 false e,P 1 29 false 5,P 1 29 true 4,
      P 1 29 true 5,↑(middleOriginal 1 29),?_,?_,b.old5,b.new4,b.new5,?_⟩
    · rw [Int.cast_natCast]
    · rw [Int.cast_natCast,← old_total]
      exact b.original 1 28 (by decide) (by unfold live edgeCut; decide) (by decide)
    · intro r h
      change total P 1 29 true ≤ _
      rw [new_total]
      exact (add_le_add (sum_le_sum b.other) le_rfl).trans h

theorem retained {P : Tariff}
    (localCap : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ e ∈ endpoints false (extra k (i+1)),
        W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
          deepAt j k (i+1) a r ∧ atPeak k false (extra k (i+1)) e a r)) ≤
            P k (i+1) (extra k (i+1)) e)
    (k : Fin 3) (i : ℕ) (hi : i ∈ range 98) (hl : live k i) (hq : i+1 < 46) :
    middlePhysical k (i+1) ≤ row P k (i+1) := by
  unfold middlePhysical
  rw [date_partition k (extra k (i+1)),mul_sum]
  exact sum_le_sum (localCap k i hi hl hq)

#print axioms old_total
#print axioms new_total
#print axioms change_bound
#print axioms retained
end MiddleBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
