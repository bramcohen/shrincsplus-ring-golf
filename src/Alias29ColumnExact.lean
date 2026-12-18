import Alias29ColumnSubject
import Alias29ColumnTranslate
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match (Shp)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 11000
set_option exponentiation.threshold 10000
variable {D : Type} [DecidableEq D]

structure Exact (s : Shp) (t : Tr) (p : Placement D (Address s)) extends Schedule s p where
  replay : ∀ (x : D → Ans) (z : Sites → Ans) (h : Hash) (xs : List Node),
    observe p (left.install x z) = physicalRead h xs s →
    (evalWithAnswerFn h (searchM (htCtx 3 0 xs) t 9)).map (Prod.map VT.val VT.val) =
      (Top.choose (plan x) (vis z)).map (restore z)

def make (s : Shp) (t : Tr) (et : shp t = s) (es : tr 3 = s) (ok : layout t = true)
    (p : Placement D (Address s)) : Exact s t p := by
  subst s
  cases t with
  | tip => contradiction
  | join b n l r =>
    have eb : b = 19 := by
      by_contra ne
      rw [layout.eq_def] at ok
      split at ok
      next heq => exact ne (Tr.join.inj heq).1
      · contradiction
    subst b
    change (branch l && branch r) = true at ok
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp ok
    let sp := spacious3 19 n (shp l) (shp r) es
    let a := Slice.prepare (l:=shp l) (r:=shp r) p sp n
      (fun x => subject l L 8 0 (Slice.low p x))
      (fun x => subject r R 8 1 (Slice.right p x).1) (fun _ => l.cap + r.cap)
    refine ⟨a,?_⟩
    intro x z h xs eq
    have same := Slice.same p sp x z
    let y := (Slice.left p sp).install x z
    change ((Slice.low p y,Slice.read p y),Slice.right p y) =
      assign (shp (.join 19 n l r)) (fun j => readSite h (below (htCtx 3 0 xs).lv (shp (.join 19 n l r)) 9 0 j)) at eq
    rw [show Slice.low p y = Slice.low p x from Slice.low_eq p same,
      show Slice.right p y = Slice.right p x from Slice.right_eq p same,below_eq h xs] at eq
    exact atLists h (htCtx 3 0 xs) n l r 9 L R sp z _ _ _ eq (Slice.reads p sp x z)
#print axioms make
end
end Alias29.Shortage.Replay
