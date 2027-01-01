import HeavyCloseCollect2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

def parcels (r : Row) (t : ℕ) (l : Layer) := pooled (l.map (parcel r t))

def advance (r : Row) (t : ℕ) (l : Layer) : Layer :=
  collect (if closing r t then
    (parcels r t l).flatMap (fun v => output r t v.1 v.2)
  else l.flatMap (edges LastRank.oracle r t))

variable {r : Row} {t : ℕ} {l : Layer}

theorem advance_ok (h : AllCounts r l) (t : ℕ) : AllCounts r (advance r t l) := by
  apply collect_ok
  split
  · have ok : valid r (parcels r t l) := by
      apply pooled_ok
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact parcel_ok (h x hx) t
    intro x hx
    obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
    exact output_ok (ok v hv) t v.2 x hx
  · rw [LastRank.oracle_eq]
    intro x hx
    obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
    exact (h v hv).edges_ok t v.2 x hx

theorem advance_bound (h : AllCounts r l) (t : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    value (step rankPrice r t f) l ≤ value f (advance r t l) := by
  rw [advance,value_collect]
  split
  · rename_i cl
    refine le_trans (b := total r t f (parcels r t l)) (le_of_eq ?_) ?_
    · rw [parcels,pooled_eq,total,List.map_map,value]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      exact parcel_eq (h x hx) cl f
    · rw [total,value,sum_bind]
      apply List.sum_le_sum
      intro v _
      exact output_bound cl v.1 v.2 f nn
  · rw [LastRank.oracle_eq]
    exact value_edges _ (fun v _ => step_bound _ _ _ v.1 v.2 _ nn)

#print axioms advance_ok
#print axioms advance_bound
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
