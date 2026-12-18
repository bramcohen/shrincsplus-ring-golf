import Alias29ColumnFamilyCongruent
import Alias29ColumnFamilyUnfailed
import Alias29ColumnFamilyShapes
import Alias29ColumnFamilyCut
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open OracleComp OracleSpec FieldTree FieldTree.Sr FieldTree.Sr.Signer
open scoped Classical
set_option maxRecDepth 2200
set_option maxHeartbeats 310000

def limit (i : Nat) := if i < 3 then Cycles.h i + 1 else Cycles.h i
def judge (i t : Nat) := accU (skipOK (layer i)) (layer i) t
def exactCut : Cut := fun i x z => ∃ (h : Hash) (c : Ctx),
    HEq (orcT h c (model i) (limit i) 0) (parse i z) ∧
    evalWithAnswerFn h (fullUP c (judge i x.t) (model i) (limit i)) = none

def failSpace (i : Nat) (x : Check i) (a : Shp) (p : Space a) :=
  ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a p.1 ∨
  lost (gate (layer i) x.t x.s) (offer i x.t) p.2
    (lst Alias29.Shortage.merkleNodeOf rsd a p.1) 14 = true

theorem failSpace_eq {i : Nat} (x : Check i) {a b : Shp} {p : Space a} {q : Space b}
    (eq : a = b) (e : HEq p q) : failSpace i x a p ↔ failSpace i x b q := by
  subst b
  rw [eq_of_heq e]
theorem not_found (h : Hash) (c : Ctx) (i : Nat) (x : Check i) (s : x.s = ranks (layer i))
    (t : Tr) (wf : WFt t) (br : Replay.branch t = true)
    (miss : evalWithAnswerFn h (fullUP c (judge i x.t) t (limit i)) = none) :
    failSpace i x (shp t) (orcT h c t (limit i) 0) := by
  have hi : layer i ≤ 3 := by unfold layer;split <;> omega
  cases t with
  | tip => contradiction
  | join b n l r =>
    unfold failSpace
    rw [s]
    by_contra! no
    exact SearchP.unfailed h c (judge i x.t) _ _ (ok_iff hi x.t) (refused_iff hi rfl x.t)
      wf no.1 (by simpa using no.2) miss

theorem exact_selected {D : Finset Query} {A : Type} {l : Nat} [Fintype A]
    (t : Layer D A l) (z : D → Ans) (a : A) (h : Hash) (c : Ctx)
    (s : (t.checks a z).s = ranks (layer (t.profile a)))
    (e : HEq (orcT h c (model (t.profile a)) (limit (t.profile a)) 0)
        (parse (t.profile a) (t.read z a))) :
    a ∈ selected exactCut t z ↔
    evalWithAnswerFn h (fullUP c (judge (t.profile a) (t.checks a z).t)
      (model (t.profile a)) (limit (t.profile a))) = none := by
  rw [selected,Finset.mem_filter,t.mem]
  constructor
  · rintro ⟨_,g,d,f,u⟩
    rw [Inputs.full_same _ _ (eq_of_heq (e.trans f.symm))]
    exact u
  · intro miss
    obtain ⟨compat,wf,br⟩ := treeFacts (t.small a) (t.nt a)
    exact ⟨(failSpace_eq _ compat e).mp (not_found h c _ _ s _ wf br miss),h,c,e,miss⟩
#print axioms exact_selected
end
end Alias29.Shortage.Keys.Family
