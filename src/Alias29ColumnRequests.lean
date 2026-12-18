import Alias29SrModelLazy
import Alias29ColumnWarmCut
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open Alias29.Shortage.Warm
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
variable (h : Hash) (c : Ctx) (b : Nat) (l r : Tr) (k i : Nat)
abbrev Pair := Node × Node
def found (s : Half) :=
  evalWithAnswerFn h (fillM b (nextM c l (k - 1) (2 * i))
    (nextM c r (k - 1) (2 * i + 1)) (l.cap + r.cap) s)
def pick (s : Half) : Option (Pair × Half) :=
  match found h c b l r k i s with
  | (true,t) => match t.q with
    | u::us => some ((u.1.val,u.2.val),{t with q := us})
    | [] => none
  | _ => none
def fetch (f : Half → Option (Pair × Half)) : Nat → Half → List Pair
  | 0,_ => []
  | n+1,s =>
    match f s with
    | some (j,t) => j :: fetch f n t
    | none => []
def requests := fetch (pick h c b l r k i)
def advance (n : Nat) (s : Half) (z : List (Pair × Node)) :=
  evalWithAnswerFn h (nextM c (.join b n l r) k i (.join z s.l s.r s.xs s.ys s.q))
theorem advance_fail (n : Nat) (s : Half) (z : List (Pair × Node))
    (e : z.length ≥ n ∨ pick h c b l r k i s = none) :
    (advance h c b l r k i n s z).1 = none := by
  unfold advance
  rw [nextM]
  split
  next hn =>
    have no := e.resolve_left (Nat.not_le.mpr hn)
    unfold pick found at no
    rw [evalWithAnswerFn_bind]
    cases f : evalWithAnswerFn h (fillM b (nextM c l (k-1) (2*i))
        (nextM c r (k-1) (2*i+1)) (l.cap+r.cap) s) with
    | mk ok t =>
      rw [f] at no
      cases ok <;> cases g : t.q <;>
        simp only [g,evalWithAnswerFn_pure,reduceCtorEq] at no ⊢
  · rw [evalWithAnswerFn_pure]
#print axioms advance_fail
end
end Alias29.Images.FieldTree.Sr.Signer
