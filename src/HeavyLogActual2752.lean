import HeavyLogCharges2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

variable (p : Fin n → X) (i : Fin n) (f : Fin n → L) (l : L)

theorem at_pre (w : Fin n) :
    w ∈ prior i (pre i.val f) l ↔ w < i ∧ f w = l := by
  rw [prior,mem_filter,mem_univ,true_and]
  by_cases lt : w < i
  · simp only [pre,if_pos (show w.val < i.val from lt),Option.some.injEq]
  simp [lt]

theorem fresh (no : ∀ w < i, f w ≠ l) :
    recent p i (pre i.val f) l = none := by
  unfold recent
  refine dif_neg ?_
  rintro ⟨w,hw⟩
  obtain ⟨lt,eq⟩ := (at_pre i f l w).mp hw
  exact no w lt eq

theorem adjacent (w : Fin n) (lt : w < i) (eq : f w = l)
    (gap : ∀ a, w < a → a < i → f a ≠ l) :
    recent p i (pre i.val f) l = some (p w) := by
  have mem := (at_pre i f l w).mpr ⟨lt,eq⟩
  have h : (prior i (pre i.val f) l).Nonempty := ⟨w,mem⟩
  have greatest : (prior i (pre i.val f) l).max' h = w := by
    apply le_antisymm _ (le_max' _ _ mem)
    have last := (at_pre i f l _).mp (max'_mem _ h)
    exact le_of_not_gt fun gt => gap _ gt last.1 last.2
  rw [recent,dif_pos h,greatest]
end Log

#print axioms Log.at_pre
#print axioms Log.fresh
#print axioms Log.adjacent
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
