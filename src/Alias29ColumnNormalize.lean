import Alias29ColumnFill
import Alias29ColumnOutcomeReplay
import Alias29ColumnOffer
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match (exl luv prs)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
variable (h : Hash) (c : Ctx) (n : Nat) (tl tr : Tr) (k : Nat)
    (sp : Spacious (shp tl)) (z : Sites → Ans)
    (w : Warm (shp tl) (orcT h c tl (k-1) 0).1) (u : Warm (shp tr) (orcT h c tr (k-1) 1).1)
    (read : ∀ j ∈ exl merkleNodeOf rsd (shp tl) (orcT h c tl (k-1) 0).1,
        (orcT h c tl (k-1) 0).2 j = z ((slots sp (orcT h c tl (k-1) 0).1).index j))
    (fl : Feeds (pull h c (k-1) 0 tl) (nodeValues h c (k-1) 0 tl w) [] (St.init tl))
    (fr : Feeds (pull h c (k-1) 1 tr) (nodeValues h c (k-1) 1 tr u) [] (St.init tr))
include read fl fr in
theorem normalized :
    (evalWithAnswerFn h (searchM c (.join 19 n tl tr) k)).map (Prod.map VT.val VT.val) =
      (Top.choose (planFor sp w (orcT h c tr (k-1) 1) u (tl.cap+tr.cap)) (vis z)).map (restore z) := by
  let p := planFor sp w (orcT h c tr (k-1) 1) u (tl.cap+tr.cap)
  have el : p.left.warm.map (val z) = nodeValues h c (k-1) 0 tl w :=
    asValues sp z _ read _ w.sub
  have er : p.right.warm.map rval = nodeValues h c (k-1) 1 tr u := by
    unfold p planFor nodeValues
    simp only [List.map_map,Function.comp_def,rval_right]
  have act := fill_eq h (nextM c tl (k-1) 0) (nextM c tr (k-1) 1) z p.fuel
    (St.init tl) (St.init tr) [] [] [] p.left.warm [] p.right.warm rfl rfl
    (by rw [el];exact fl) (by rw [er];exact fr)
  rw [outcome,UV_eq,UV_eq,sameNode]
  change (active _ _ _ p.fuel ⟨_,_,[],[],[]⟩).or _ = (Top.choose p (vis z)).map _
  rw [act,Top.choose]
  cases e : Top.fill (vis z) p.fuel p.left.warm p.right.warm [] [] with
  | found i y => rfl
  | fallback xs ys =>
    have b := offered sp w (orcT h c tr (k-1) 1) u (tl.cap+tr.cap) z _ read xs ys e
    dsimp only
    rw [first_eq,← b.1,← b.2]
    rfl
#print axioms normalized
end
end Alias29.Shortage.Replay
