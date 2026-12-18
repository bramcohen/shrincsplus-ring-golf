import Alias29ColumnProfile
import Alias29ColumnPrepare
namespace Alias29.Shortage.Replay
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open ShrincsGolf
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 9500
set_option exponentiation.threshold 10000
variable (h : Hash) (xs : List Node)

def readSite (x : Site) : Ans := h (wireHN 3 0 x.i (x.k-1) x.n x.a x.b)
theorem here_eq (t : Tr) (k i : Nat) :
    (fun j => readSite h (here (htCtx 3 0 xs).lv (shp t) k i j)) = (orcT h (htCtx 3 0 xs) t k i).2 := by
  cases t <;> rfl

theorem below_eq (t : Tr) (k i : Nat) :
    assign (shp t) (fun j => readSite h (below (htCtx 3 0 xs).lv (shp t) k i j)) =
      (orcT h (htCtx 3 0 xs) t k i).1 := by
  induction t generalizing k i with
  | tip => exact Subsingleton.elim (α:=Unit) _ _
  | join b n l r ihl ihr =>
    apply Prod.ext
    · exact Prod.ext (ihl (k-1) (2*i)) (here_eq h xs l (k-1) (2*i))
    · exact Prod.ext (ihr (k-1) (2*i+1)) (here_eq h xs r (k-1) (2*i+1))

def physicalRead (s : Shp) :=
  assign s (fun j => readSite h (below (htCtx 3 0 xs).lv s 9 0 j))

open Final Alias29.Contest
open scoped Classical
attribute [local irreducible] siteBook
theorem asRead {D : Finset Query} (inc : siteBook ⊆ D) (v : Lower D) (x : D → Ans)
    (e : v.leaves x = (htCtx 3 0 xs).lv) :
    observe (physical inc v) x = physicalRead (table x) xs (tr 3) := by
  unfold observe physicalRead
  apply congrArg (assign _)
  funext j
  let d := wireAddress inc (v.leaves x) j
  have a : x d = table x d.val := by
    unfold table extend
    simp [d.property]
  change x d = _
  rw [a]
  change table x (below (v.leaves x) (tr 3) 9 0 j).query = _
  rw [Site.wire (addressOK (v.leaves x) j),e]
  rfl
#print axioms asRead
#print axioms below_eq
end
end Alias29.Shortage.Replay
