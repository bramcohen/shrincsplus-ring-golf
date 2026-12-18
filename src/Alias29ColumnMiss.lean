import Alias29Concrete
import Alias29ColumnTop
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.SearchCost
open Short2755.Primary.RootGame.Alias29.Column
noncomputable section
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def offered : ∀ s : Shp, Orc Node Ans s → List (Node × Node)
  | tip _, _ => []
  | join b _ l r, o => prs (eqr (rsd b)) (luv merkleNodeOf rsd l o.1) (luv merkleNodeOf rsd r o.2)
def positive : Shp → Bool
  | tip _ => false
  | join _ n _ _ => decide (0 < n)

theorem hasOffer (s : Shp) (o : Orc Node Ans s) (hs : positive s)
    (ok : Fulln fullScan s o) : offered s o ≠ [] := by
  cases s with
  | tip _ => contradiction
  | join b n l r =>
    exact full_top merkleNodeOf rsd b n l r o (of_decide_eq_true hs) ok

abbrev Tape := Orc Node Ans (tr 3)
def emptyTop (o : Tape) := offered (tr 3) o = []
theorem topFailure : pr emptyTop ≤ (1:ℝ)/2^132 := by
  have t := scan_failure fullScan 3 (by decide)
  refine (pr_mono (P:=emptyTop) (Q:=fun o : Tape => ¬Fulln fullScan (tr 3) o)
    (fun o e h => hasOffer _ o (by decide +kernel) h e)).trans ?_
  simpa [quant] using t

variable {J : Type} [DecidableEq J]
structure Presented (p : Top.Plan J) (v : View J) (x y : Node) : Prop where
  fallback : ∀ xs ys, Top.fill v p.fuel p.left.warm p.right.warm [] [] = .fallback xs ys →
    ∃ i ∈ Top.batch p.left v.equal xs, ∃ r ∈ Top.batch p.right (· == ·) ys,
      (v.low i).val = x.toNat % 524288 ∧ r.val = y.toNat ∧
      x.toNat % 524288 = y.toNat % 524288

theorem onMiss (p : Top.Plan J) (v : View J) (o : Tape)
    (links : ∀ pair ∈ offered (tr 3) o, Presented p v pair.1 pair.2)
    (miss : Top.choose p v = none) : emptyTop o := by
  unfold emptyTop
  by_contra ne
  obtain ⟨pair,m⟩ := List.exists_mem_of_ne_nil _ ne
  unfold Top.choose at miss
  split at miss
  · cases miss
  next xs ys eq =>
    obtain ⟨i,hi,r,hr,lo,rv,e⟩ := (links pair m).fallback xs ys eq
    unfold Top.first at miss
    have mem : (i,r) ∈ (Top.batch p.left v.equal xs).flatMap
        (fun a => (Top.batch p.right (· == ·) ys).map fun b => (a,b)) :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
    have m' : Top.agree v (i,r) = true := by
      unfold Top.agree
      apply decide_eq_true
      exact lo.trans (e.trans (congrArg (· % 524288) rv.symm))
    exact (List.find?_eq_none.mp miss _ mem) m'
#print axioms topFailure
#print axioms onMiss
end
end Alias29.Shortage
