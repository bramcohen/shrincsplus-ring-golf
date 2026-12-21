import Uniform2754ChainLateProofDpActions

/-! Distribute the activation operator over lists of possible mask splits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

variable (n j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist) (i : ℕ) (w : ℚ)

theorem actions_add (f g : Output → ℚ) :
    actions n j t coarse rate h i w (fun o => f o + g o) =
      actions n j t coarse rate h i w f + actions n j t coarse rate h i w g := by
  unfold actions
  dsimp only
  generalize t - (if t < startDate j then 0 else startDate j) = age
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro mode _
  rw [add_add_add_comm]
  congr 1
  · split <;> simp [mul_add]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split
  · simp
  rw [add_add_add_comm]
  congr 1
  · split
    · simp only [mul_add]; ac_rfl
    · simp
  split
  · rw [←sum_add_distrib]
    apply sum_congr rfl
    intro c _
    generalize (if a = c then 1 else 0 : ℕ) = drop
    split <;> simp [mul_add]
  · simp

theorem actions_list {α : Type} (L : List α) (F : α → Output → ℚ) :
    actions n j t coarse rate h i w (fun o => (L.map fun q => F q o).sum) =
      (L.map fun q => actions n j t coarse rate h i w (F q)).sum := by
  induction L with
  | nil => simp [actions]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [actions_add,ih]

#print axioms actions_list
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
