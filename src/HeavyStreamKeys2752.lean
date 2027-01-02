import HeavyStreamMap2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

variable {a : Store} (h : Good a) (v : Parcel)
include h

theorem keys_eq : (push a v).keys =
    if key v.1 ∈ a.keys then a.keys else key v.1 :: a.keys := by
  by_cases e : key v.1 ∈ a.keys
  · have ne := (h.2 _).mp e
    cases l : lookup a (key v.1) with
    | nil => exact False.elim (ne l)
    | cons p ps => simp [push,l,e]
  have l : lookup a (key v.1) = [] := by
    by_contra n
    exact e ((h.2 _).mpr n)
  simp [push,l,e]

theorem push_good : Good (push a v) := by
  constructor
  · rw [keys_eq h v]
    split
    · exact h.1
    · rename_i e
      exact List.nodup_cons.mpr ⟨e,h.1⟩
  intro i
  rw [keys_eq h v]
  by_cases ne : i = key v.1
  · subst i
    rw [here]
    split <;> rename_i e <;> simp [e,merge_ne]
  rw [away a v i ne,← h.2]
  split <;> simp [ne]

theorem fold_good (l : Parcels) : Good (l.foldl push a) := by
  induction l generalizing a with
  | nil => exact h
  | cons p l ih => exact ih (push_good h p)

#print axioms keys_eq
#print axioms push_good
#print axioms fold_good
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
