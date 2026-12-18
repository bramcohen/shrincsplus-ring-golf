import Alias29ColumnPad
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 1400

theorem count_unique {T R : Type} [DecidableEq R] (f : T → R) (w : List T) (nd : w.Nodup)
    (i : T) (u : ∀ j ∈ w, j ≠ i → f j ≠ f i) : (w.map f).count (f i) ≤ 1 := by
  by_cases h : i ∈ w
  · exact le_of_eq ((count_map_eq_one f w nd i h).mpr u)
  · have hn : f i ∉ w.map f := by
      intro e
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp e
      exact u j hj (fun a => h (a ▸ hj)) eq
    rw [List.count_eq_zero_of_not_mem hn]
    decide

#print axioms count_unique
end
end Alias29.Shortage
