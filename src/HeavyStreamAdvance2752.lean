import HeavyStreamValid2752
import HeavyCloseAdvance2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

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

#print axioms frontier_ok
#print axioms advance_ok
#print axioms advance_bound
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
