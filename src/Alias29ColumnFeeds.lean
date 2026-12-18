import Alias29ColumnAdvance
import Alias29ColumnModelScan
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open Alias29.Shortage.Warm
open ShrincsGolfCandidate.Match (exl)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

/-- A list of proposed values with reading stopped at its first twin. -/
def Feeds (nx : St → Option VT × St) : List Node → List Node → St → Prop
  | [], _, s => (nx s).1 = none
  | x::xs, ys, s =>
    (nx s).1.map VT.val = (if x ∈ ys then none else some x) ∧
    (x ∉ ys → Feeds nx xs (ys ++ [x]) (nx s).2)

variable (h : Hash) (c : Ctx) (b n : Nat) (l r : Tr) (k i : Nat)
def shelf : List Pair :=
  exl Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd (shp (.join b n l r)) (orcT h c (.join b n l r) k i).1
def pull (t : Tr) (s : St) := evalWithAnswerFn h (nextM c t k i s)
abbrev Can (t : Tr) (s : St) := ∃ m, Inv h c t k i m s

theorem canStep (t : Tr) {s : St} (can : Can h c k i t s)
    (live : (pull h c k i t s).1 ≠ none) : Can h c k i t (pull h c k i t s).2 := by
  obtain ⟨m,ok⟩ := can
  rcases (next_spec h c t k i m s ok).2 with ⟨_,_,_,_,valid⟩|⟨dead,_⟩
  · exact ⟨_,valid⟩
  · exact (live dead).elim

theorem onShelf {s : Half} {z : List (Pair × Node)}
    (can : Can h c k i (.join b n l r) (stateAt s z)) :
    ∀ u ∈ z, u.1 ∈ shelf h c b n l r k i ∧ u.2 = jv h c k i u.1 := by
  obtain ⟨m,ok⟩ := can
  unfold stateAt at ok
  rw [Inv] at ok
  obtain ⟨mn,_,eq,_⟩ := ok
  rw [eq]
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  exact ⟨inBook h c b n l r k i j (List.mem_of_mem_take (i:=m) (by
    rw [List.take_take, Nat.min_eq_left mn]
    exact hj)),rfl⟩
#print axioms onShelf
end
end Alias29.Images.FieldTree.Sr.Signer
