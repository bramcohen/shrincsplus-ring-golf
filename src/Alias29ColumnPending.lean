import Alias29ColumnPairs
namespace Alias29.Shortage.Replay
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000
abbrev NextOne := St → OracleComp HashSpec (Option VT × St)
variable (h : Hash) (nl nr : NextOne) (z : Sites → Ans)
def res (s : Top.Stop Sites) : Option Pair :=
  match s with
  | .found i y => some (restore z (i,y))
  | .fallback _ _ => none
def headPair (q : List (VT × VT)) := q.head?.map (Prod.map VT.val VT.val)
def active (n : ℕ) (s : Half) :=
  headPair (evalWithAnswerFn h (fillM 19 nl nr n s)).2.q

def proposed (p : Option (Sites × Top.Right)) (u : Top.Stop Sites) : Top.Stop Sites :=
  match p with | some (i,y) => .found i y | none => u
theorem commit (n : ℕ) (s : Half) (p : Option (Sites × Top.Right)) (u : Top.Stop Sites)
    (eq : p.map (restore z) = headPair s.q)
    (ih : active h nl nr n {s with q := []} = res z u) :
    active h nl nr n s = res z (proposed p u) := by
  cases s with
  | mk l r xs ys q =>
    cases q with
    | nil =>
      cases p with
      | none => exact ih
      | some v => contradiction
    | cons a q =>
      have mem : active h nl nr n ⟨l,r,xs,ys,a::q⟩ = headPair (a::q) := by
        cases n <;> simp [active,fillM,evalWithAnswerFn_pure]
      rw [mem,←show _ = headPair (a::q) from eq]
      cases p with
      | none => contradiction
      | some v => rfl
theorem pairsR (xs : List VT) (y : VT) :
    (xs.filter fun x => agree 19 x.val y.val).map (fun x => (x,y)) = pairs 19 xs [y] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> rename_i e <;> simp [pairs,e] at ih ⊢ <;> exact ih
theorem pairsL (x : VT) (ys : List VT) :
    (ys.filter fun y => agree 19 x.val y.val).map (fun y => (x,y)) = pairs 19 [x] ys := by
  simp [pairs]
theorem linked (xs : List Sites) (ys : List Top.Right) (a b : List VT)
    (ea : a.map VT.val = xs.map (val z)) (eb : b.map VT.val = ys.map rval) :
    (Top.first (vis z) xs ys).map (restore z) = headPair (pairs 19 a b) := by
  rw [first_eq,headPair,←List.head?_map,map_pairs,ea,eb]
#print axioms commit
#print axioms linked
end
end Alias29.Shortage.Replay
