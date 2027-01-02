import HeavyStreamFold2752
import HeavyCloseAdvance2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace ClosePool.Stream

set_option maxHeartbeats 1300000

section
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
end

def frontier (r : Row) (t : ℕ) (l : Layer) := l.flatMap (edges LastRank.oracle r t)
def grouped (r : Row) (t : ℕ) (l : Layer) := build (l.map (parcel r t))
def finish (r : Row) (t : ℕ) (ps : Parcels) :=
  collect (ps.flatMap fun v => output r t v.1 v.2)

def advance (r : Row) (t : ℕ) (l : Layer) : Layer :=
  if closing r t then finish r t (grouped r t l)
  else if t%4 = 2 then frontier r t l else collect (frontier r t l)

variable {r : Row} {l : Layer}

theorem frontier_ok (h : AllCounts r l) (t : ℕ) : AllCounts r (frontier r t l) := by
  rw [frontier,LastRank.oracle_eq]
  intro x hx
  obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
  exact (h v hv).edges_ok t v.2 x hx

theorem advance_ok (h : AllCounts r l) (t : ℕ) : AllCounts r (advance r t l) := by
  rw [advance]
  split
  · apply collect_ok
    have ok : valid r (grouped r t l) := by
      apply build_ok
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact parcel_ok (h x hx) t
    intro x hx
    obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
    exact output_ok (ok v hv) t v.2 x hx
  split
  · exact frontier_ok h t
  exact collect_ok (frontier_ok h t)

theorem advance_bound (h : AllCounts r l) (t : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    value (step rankPrice r t f) l ≤ value f (advance r t l) := by
  rw [advance]
  split
  · rename_i cl
    rw [finish,value_collect]
    refine le_trans (b := total r t f (grouped r t l)) (le_of_eq ?_) ?_
    · rw [grouped,build_eq,total,List.map_map,value]
      exact congrArg List.sum (List.map_congr_left fun x hx => parcel_eq (h x hx) cl f)
    · rw [total,value,sum_bind]
      exact List.sum_le_sum fun v _ => output_bound cl v.1 v.2 f nn
  have le : value (step rankPrice r t f) l ≤ value f (frontier r t l) := by
    rw [frontier,LastRank.oracle_eq]
    exact value_edges _ (fun v _ => step_bound _ _ _ v.1 v.2 _ nn)
  split
  · exact le
  rw [value_collect]
  exact le

end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
