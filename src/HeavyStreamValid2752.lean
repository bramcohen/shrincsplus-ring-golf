import HeavyStreamFold2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

variable {r : Row}

def Safe (r : Row) (a : Store) := ∀ i, valid r (lookup a i)

theorem merge_ok {v : Parcel} {ps : Parcels} (hv : Counts r v.1) (ok : valid r ps) :
    valid r (merge ps v) := by
  cases ps with
  | nil =>
    intro y hy
    have eq : y = v := List.mem_singleton.mp hy
    exact eq.symm ▸ hv
  | cons p ps =>
    obtain ⟨s,b⟩ := p
    rw [merge]
    split
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · exact ok _ List.mem_cons_self
      exact ok _ (List.mem_cons_of_mem _ m)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact hv
    exact ok y m

theorem push_ok {v : Parcel} {a : Store} (h : Safe r a) (hv : Counts r v.1) :
    Safe r (push a v) := by
  intro i
  by_cases e : i = key v.1
  · subst i
    rw [here]
    exact merge_ok hv (h _)
  rw [away a v i e]
  exact h _

theorem fold_ok {a : Store} (h : Safe r a) {ps : Parcels} (ok : valid r ps) :
    Safe r (ps.foldl push a) := by
  induction ps generalizing a with
  | nil => exact h
  | cons p ps ih =>
    exact ih (push_ok h (ok p List.mem_cons_self))
      (fun y hy => ok y (List.mem_cons_of_mem _ hy))

theorem build_ok {ps : Parcels} (ok : valid r ps) : valid r (build ps) := by
  have start : Safe r {} := by simp [Safe,lookup,valid,Std.TreeMap.getD_emptyc]
  intro y hy
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
  exact fold_ok start ok i y hi

#print axioms merge_ok
#print axioms push_ok
#print axioms fold_ok
#print axioms build_ok
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
