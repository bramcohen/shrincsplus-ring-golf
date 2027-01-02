import ShrinkEndpoints2752
import Uniform2754RimArithmeticScaleAdaptiveCover

/-!
Statement and proofs; built by the lead before landing.

Statement first. `B6-5e` helper for `ScaleAdaptiveCompact500..900`:
* `buildClaims`: groups contiguous equal-pattern lines from `sorted jobsXX` into
  `(p, left, ShrinkEndpoints2752.build left)` triples;
* `RTree` + `buildRTree` + `RTree.get`: depth-9 balanced binary tree for `O(9)` kernel lookup
  of `rightNNNN` aliases;
* `ready_drop_step`: chunked `decide +kernel` induction step proving `ready claims = true`.
Namespace `Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive`.
Status of pieces: all declarations are status (a) (zero open inputs).
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive

def buildClaims (ls : List Line) : List Claim :=
  let rec go : List Line → Option (Pool.Pattern × List Pair) → List Claim → List Claim
    | [], none, acc => acc.reverse
    | [], some (p, ps), acc =>
      let left := ps.reverse
      ((p, left, ShrinkEndpoints2752.build left) :: acc).reverse
    | (p, pair) :: rest, none, acc =>
      go rest (some (p, [pair])) acc
    | (p, pair) :: rest, some (curP, ps), acc =>
      if p == curP then
        go rest (some (curP, pair :: ps)) acc
      else
        let left := ps.reverse
        go rest (some (p, [pair])) ((curP, left, ShrinkEndpoints2752.build left) :: acc)
  go ls none []

inductive RTree where
  | leaf (e : Endpoints)
  | node (l r : RTree)

private def rTreeToExpr : RTree → Lean.Expr
  | .leaf e => Lean.mkApp (.const ``RTree.leaf []) (Lean.toExpr e)
  | .node l r => Lean.mkApp2 (.const ``RTree.node []) (rTreeToExpr l) (rTreeToExpr r)

instance : Lean.ToExpr RTree where
  toExpr := rTreeToExpr
  toTypeExpr := .const ``RTree []

def RTree.build (f : ℕ → Endpoints) : ℕ → ℕ → ℕ → RTree
  | 0, base, _ => .leaf (f base)
  | d + 1, base, step => .node (RTree.build f d base (2 * step)) (RTree.build f d (base + step) (2 * step))

def RTree.get : ℕ → RTree → ℕ → Endpoints
  | _, .leaf e, _ => e
  | 0, .node l _, _ => RTree.get 0 l 0
  | d + 1, .node l r, n => if n % 2 == 0 then RTree.get d l (n / 2) else RTree.get d r (n / 2)

def buildRTree (cs : List Claim) : RTree :=
  let arr := cs.toArray
  RTree.build (fun idx => (arr.getD idx ([], [], [])).2.2) 9 0 1

theorem ready_drop_step {cs : List Claim} {lo hi : ℕ} (hle : lo ≤ hi)
    (hchunk : ((cs.drop lo).take (hi - lo)).all (fun a => verifyRoute a.2.1 a.2.2) = true)
    (hrest : (cs.drop hi).all (fun a => verifyRoute a.2.1 a.2.2) = true) :
    (cs.drop lo).all (fun a => verifyRoute a.2.1 a.2.2) = true := by
  have h1 : cs.drop lo = (cs.drop lo).take (hi - lo) ++ (cs.drop lo).drop (hi - lo) :=
    (List.take_append_drop (hi - lo) (cs.drop lo)).symm
  rw [List.drop_drop, Nat.add_comm lo (hi - lo), Nat.sub_add_cancel hle] at h1
  rw [h1, List.all_append, hchunk, hrest]
  rfl

theorem ready_of_drop0 {cs : List Claim}
    (h : (cs.drop 0).all (fun a => verifyRoute a.2.1 a.2.2) = true) :
    ready cs = true := h

#print axioms ready_drop_step
#print axioms ready_of_drop0

abbrev readyChunk (cs : List Claim) (lo n : ℕ) : Prop :=
  ((cs.drop lo).take n).all (fun a => verifyRoute a.2.1 a.2.2) = true

abbrev readyTail (cs : List Claim) (lo : ℕ) : Prop :=
  (cs.drop lo).all (fun a => verifyRoute a.2.1 a.2.2) = true

theorem readyStep {cs : List Claim} {lo n hi : ℕ}
    (hchunk : readyChunk cs lo n) (hrest : readyTail cs hi)
    (h : lo + n = hi := by rfl) : readyTail cs lo := by
  cases h
  exact ready_drop_step (Nat.le_add_right lo n)
    (by simpa only [Nat.add_sub_cancel_left] using hchunk) hrest

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
