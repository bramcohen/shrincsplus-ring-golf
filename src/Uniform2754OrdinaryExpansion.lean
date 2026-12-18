import Uniform2754OrdinaryDiscountAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [DecidableEq H]

/-- Sum over the score of a selected contributor only. All unselected
    contributors stay available, independently of unseen scores. -/
def expanded (rule : ℕ → ℕ → Move) (A : H → ℕ → Prop) (F : Finset H → ℚ) :
    ℕ → ℕ → Finset H → ℕ → Finset H → ℚ
  | 0,_,_,_,V => F V
  | n+1,h,S,k,V =>
    if k=0 then F V else
    match rule h k with
    | .stop => F V
    | .draw =>
      ∑ i ∈ S, ∑ j ∈ levels.filter (fun j => 0 < j ∧ j ≤ h ∧ A i j),
        ((min j k : ℕ):ℚ)/k * expanded rule A F n h (S.erase i) (k-j) (insert i V)
    | .split c =>
      if k ≤ c*h then
        ∑ U ∈ ((S.filter fun i => A i h).powerset.filter fun U => U.card ≤ c),
          if k ≤ U.card*h then F (V ∪ U)
          else expanded rule A F n (lower h) (S \ U) (k-U.card*h) (V ∪ U)
      else F V

variable {rule : ℕ → ℕ → Move} {A : H → ℕ → Prop} {F : Finset H → ℚ}
theorem expandedNN (lo : ∀ V,0 ≤ F V) (n h : ℕ) (S : Finset H) (k : ℕ) (V : Finset H) :
    0 ≤ expanded rule A F n h S k V := by
  induction n generalizing h S k V with
  | zero => exact lo V
  | succ n ih =>
    rw [expanded]
    split
    · exact lo V
    split
    · exact lo V
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (ih ..)
    split
    · apply sum_nonneg
      intro U _
      split
      · exact lo _
      exact ih ..
    exact lo V

theorem expandPaid (lo : ∀ V,0 ≤ F V) {f : H → ℕ}
    (ok : ∀ i,0 < f i → f i ∈ levels ∧ A i (f i))
    (n h : ℕ) {S T : Finset H} (sub : S ⊆ T) (k : ℕ) (V : Finset H) :
    continued rule f F n h S k V ≤ expanded rule A F n h T k V := by
  induction n generalizing h S T k V with
  | zero => exact le_rfl
  | succ n ih =>
    rw [continued,expanded]
    by_cases z : k=0
    · simp only [if_pos z,le_refl]
    rw [if_neg z,if_neg z]
    cases rule h k with
    | stop => exact le_rfl
    | draw =>
      let R := S.filter fun i => f i ≤ h
      have rs : R ⊆ T := (filter_subset _ _).trans sub
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg rs ?_)
      · apply sum_le_sum
        intro i hi
        by_cases pos : 0 < f i
        · have mem :
            f i ∈ levels.filter (fun j => 0 < j ∧ j ≤ h ∧ A i j) := mem_filter.mpr ⟨(ok i pos).1,pos,(mem_filter.mp hi).2,(ok i pos).2⟩
          refine le_trans ?_ (single_le_sum (fun _ _ => mul_nonneg (by positivity) (expandedNN lo ..)) mem)
          exact mul_le_mul_of_nonneg_left (ih h (erase_subset_erase i rs) _ _) (by positivity)
        rw [show f i = 0 by omega]
        simp only [min_eq_left (Nat.zero_le _),Nat.cast_zero,zero_div,zero_mul]
        exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (expandedNN lo ..)
      exact fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (expandedNN lo ..)
    | split c =>
      simp only
      split
      · rename_i cap
        have hp : 0 < h := by
          by_contra! bad
          simp [show h=0 by omega,z] at cap
        have incl : S.filter (fun i => f i=h) ⊆ T.filter (fun i => A i h) := by
          intro i h'
          obtain ⟨m,e⟩ := mem_filter.mp h'
          exact mem_filter.mpr ⟨sub m,e ▸ (ok i (e.symm ▸ hp)).2⟩
        have masks : ((S.filter fun i => f i=h).powerset.filter fun U => U.card ≤ c) ⊆
            ((T.filter fun i => A i h).powerset.filter fun U => U.card ≤ c) := by
          intro U hu
          obtain ⟨a,b⟩ := mem_filter.mp hu
          exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp a).trans incl),b⟩
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg masks ?_)
        · apply sum_le_sum
          intro U _
          split
          · exact le_rfl
          exact ih _ (sdiff_subset_sdiff sub (Subset.refl U)) _ _
        intro U _ _
        split
        · exact lo _
        exact expandedNN lo ..
      exact le_rfl
#print axioms expandPaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
