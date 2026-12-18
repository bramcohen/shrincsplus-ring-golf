import Alias29ColumnModelScan
import Alias29ColumnFamilyShapes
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
theorem valid_all : ∀ (t : Tr) (k i : Nat),
    Goodn Alias29.Shortage.merkleNodeOf rsd (shp t) (orcT h c t k i).1 → Gd h c t k i
  | .tip _,_,_,_ => trivial
  | .join b n l r,k,i,good => by
    rw [Gd,D,E_eq h c l,E_eq h c r,agree_eq,sameNode]
    simp only [orcT,shp,Goodn] at good
    exact ⟨⟨valid_all l _ _ good.1.1,valid_all r _ _ good.1.2⟩,good.2⟩

open Alias29.SearchCost
theorem lost_map {α β : Type} (f : α → β) (x : α → Ans) (y : β → Ans)
    (A : Judge) (G B : Ans → Bool)
    (a : ∀ u, A.ok u = true ↔ G u = true)
    (u : ∀ v, A.bad v = true ↔ B v = true ∧ G v ≠ true)
    (e : ∀ p, x p = y (f p)) :
    ∀ ps j, lost A.ok A.bad x ps j = lost G B y (ps.map f) j
  | [],_ => rfl
  | _::_,0 => rfl
  | p::ps,j+1 => by
    rw [List.map_cons,lost,lost,e]
    by_cases t : G (y (f p)) = true
    · rw [if_pos ((a _).mpr t),if_pos t]
    · rw [if_neg (mt (a _).mp t),if_neg t]
      by_cases b : B (y (f p)) = true
      · rw [if_pos ((u _).mpr ⟨b,t⟩),if_pos b];exact lost_map f x y A G B a u e _ _
      · rw [if_neg (fun w => b ((u _).mp w).1),if_neg b];exact lost_map f x y A G B a u e _ _
#print axioms valid_all
#print axioms lost_map
end
end Alias29.Images.FieldTree.Sr.SearchP
