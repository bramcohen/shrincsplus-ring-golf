import Alias29ColumnPad
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 1400
section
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

def asRight (a : Ans) : Top.Right :=
  ⟨number (decode a),(components (decode a)).1⟩

theorem right_val (a : Ans) : (asRight a).val = (merkleNodeOf a).toNat :=
  Short2755.Primary.RootGame.Alias29.Column.num a
theorem same_right {a b : Ans} (e : asRight a = asRight b) : merkleNodeOf a = merkleNodeOf b := by
  apply BitVec.eq_of_toNat_eq
  rw [←right_val,e,right_val]
theorem right_unique {r : Shp} (o : Orc Node Ans r × (Inp Node r → Ans))
    (w : List (Inp Node r)) (nd : w.Nodup)
    (sub : ∀ i ∈ w, i ∈ exl merkleNodeOf rsd r o.1)
    (i : Inp Node r) (hu : Uniq (exl merkleNodeOf rsd r o.1).toFinset
        (fun j => merkleNodeOf (o.2 j)) i) :
    (w.map (fun j => asRight (o.2 j))).count (asRight (o.2 i)) ≤ 1 := by
  refine count_unique (fun j => asRight (o.2 j)) w nd i ?_
  intro j hj ne e
  exact hu j (List.mem_toFinset.mpr (sub j hj)) ne (same_right e)
#print axioms right_unique
end
end Alias29.Shortage
