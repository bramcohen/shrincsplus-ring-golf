import Uniform2754HighSourceOrderedEventOrdTransferCollect

/-! The two child maps are permutations. This identifies loads and
leg constraints at each child with the two coordinates of a plan. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
variable {ι : Type} [DecidableEq ι] (A B : Equiv.Perm ι) (L R : ι → Prop)

def loads (y : Plan ι) (c : ι) := (y (A.symm c)).1 + (y (B.symm c)).2
def enabled (y : Plan ι) : Prop :=
  ∀ i, (0 < (y i).1 → L i) ∧ (0 < (y i).2 → R i)

theorem loads_left (i : ι) (y : Plan ι) (c : ι) :
    loads A B (changeAt i sendLeft y) c =
      (if c = A i then 1 else 0) + loads A B y c := by
  simp only [loads,changeAt,Function.update_apply,sendLeft,← Equiv.symm_apply_eq]
  split_ifs <;> simp_all <;> omega

theorem loads_right (i : ι) (y : Plan ι) (c : ι) :
    loads A B (changeAt i sendRight y) c =
      (if c = B i then 1 else 0) + loads A B y c := by
  simp only [loads,changeAt,Function.update_apply,sendRight,← Equiv.symm_apply_eq]
  split_ifs <;> simp_all <;> omega

theorem enabled_left (i : ι) (y : Plan ι) :
    enabled L R (changeAt i sendLeft y) ↔ enabled L R y ∧ L i := by
  constructor
  · intro h
    have hi := h i
    simp [changeAt,sendLeft] at hi
    refine ⟨fun j => ?_,hi.1⟩
    by_cases hj : j = i
    · subst j; exact ⟨fun _ => hi.1,hi.2⟩
    · simpa [changeAt,hj] using h j
  · rintro ⟨h,hi⟩ j
    by_cases hj : j = i
    · subst j; simpa [changeAt,sendLeft,hi] using (h i).2
    · simpa [changeAt,hj] using h j

theorem enabled_right (i : ι) (y : Plan ι) :
    enabled L R (changeAt i sendRight y) ↔ enabled L R y ∧ R i := by
  constructor
  · intro h
    have hi := h i
    simp [changeAt,sendRight] at hi
    refine ⟨fun j => ?_,hi.2⟩
    by_cases hj : j = i
    · subst j; exact ⟨hi.1,fun _ => hi.2⟩
    · simpa [changeAt,hj] using h j
  · rintro ⟨h,hi⟩ j
    by_cases hj : j = i
    · subst j; simpa [changeAt,sendRight,hi] using (h i).1
    · simpa [changeAt,hj] using h j

theorem change_both (i : ι) (y : Plan ι) :
    changeAt i sendBoth y = changeAt i sendLeft (changeAt i sendRight y) := by
  simp [changeAt,sendBoth,sendLeft,sendRight]

theorem change_id (i : ι) (y : Plan ι) : changeAt i id y = y := by
  simp [changeAt]

omit [DecidableEq ι] in
theorem loads_incoming (y : Plan ι) (i : ι) :
    (incomingPlan (B.trans A.symm) y i).1 + (incomingPlan (B.trans A.symm) y i).2 =
      loads A B y (A i) := by
  simp [incomingPlan,loads]

#print axioms loads_incoming
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
