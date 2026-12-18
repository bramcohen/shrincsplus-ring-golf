import Alias29ColumnFamilySuccess
import Alias29ColumnFamilyGd
namespace Alias29.Images.FieldTree.Sr.SearchP
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match
set_option maxRecDepth 4200
set_option maxHeartbeats 290000
noncomputable section
variable (h : Hash) (c : Ctx)

open Alias29.Shortage (Ans rsd)
open Alias29.SearchCost
theorem unfailed {b n : Nat} {l r : Tr} {k : Nat}
    (A : Judge) (G B : Ans → Bool)
    (a : ∀ u, A.ok u = true ↔ G u = true)
    (u : ∀ v, A.bad v = true ↔ B v = true ∧ G v ≠ true)
    (wf : WFt (.join b n l r))
    (good : Goodn Alias29.Shortage.merkleNodeOf rsd (shp (.join b n l r))
      (orcT h c (.join b n l r) k 0).1)
    (hit : lost G B (orcT h c (.join b n l r) k 0).2
      (lst Alias29.Shortage.merkleNodeOf rsd (shp (.join b n l r)) (orcT h c (.join b n l r) k 0).1)
      14 = false) :
    evalWithAnswerFn h (fullUP c A (.join b n l r) k) ≠ none := by
  apply found h c A wf (valid_all h c _ _ _ good)
  unfold continues
  rw [lost_map (vp (XL h c l k 0) (XR h c r k 0)) (rootRead h c l r k) (fun p => h (c.ask k 0 0 p.1 p.2))
    A G B a u (fun _ => rfl), List.map_take,←D_eq,D,E_eq h c l,E_eq h c r,agree_eq,sameNode]
  exact hit
#print axioms unfailed
end
end Alias29.Images.FieldTree.Sr.SearchP
