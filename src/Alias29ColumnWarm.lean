import Alias29ColumnUnique
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 1400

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
