import SourceSelectedRow2752

/-! SourceLean2752.md, Select hot rows before the two cold sums. -/
namespace RetainPacked2752.LaneFold
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable (q : Nat) (ledger : List (List Nat)) (T : Tables)

theorem first_pair (w : State) (f : Plane) :
    coldSum q 1 w f = coldSum q 0 w f := by rfl

theorem second_pair (w : State) (f : Plane) :
    coldSum q 3 w f = coldSum q 2 w f := by rfl

def twoCold (inc fst : Bool) (w : State) (E L : Nat) :=
  let v := activated w E L
  let a := fun d => rowPlane q ledger T d inc fst w E L
  coldSum q 0 v (fun i j => a 0 i j + a 1 i j) +
    coldSum q 2 v (fun i j => a 2 i j + a 3 i j)

theorem twoCold_eq (inc fst : Bool) (w : State) (E L : Nat)
    (hq : q ≤ 28) (hw : w.k+E+L+w.x ≤ q) :
    twoCold q ledger T inc fst w E L =
      tags (fun d => lastRow 16 q (shortLanes q ledger T) d inc fst w E L) := by
  simp only [twoCold, tags, row_cold q ledger T _ inc fst w E L hq hw,
    first_pair, second_pair, cold_add, Nat.add_assoc]

def selectedPrice (fst : Bool) : Price :=
  fun inc _ w =>
    if q ≤ 28 then
      add (fun j => pay (lastWeight 16 q w j)
        (twoCold q ledger T inc fst w (j%(q+1)) (j/(q+1)))) ((q+1)^2)
    else lastPrice 16 q (shortLanes q ledger T) fst inc true w

theorem selectedPrice_eq : selectedPrice q ledger T = lastPrice 16 q (shortLanes q ledger T) := by
  funext fst inc seen w
  unfold selectedPrice
  split
  next hq =>
    rw [lastPrice]
    refine congrArg (fun f => RetainPacked2752.add f ((q+1)^2)) ?_
    funext j
    by_cases h : w.k+w.x+j%(q+1)+j/(q+1) ≤ q
    · rw [twoCold_eq _ _ _ _ _ _ _ _ hq (by omega)]
    · simp [lastWeight, h, pay]
  next => rfl

#print axioms first_pair
#print axioms second_pair
#print axioms twoCold_eq
#print axioms selectedPrice_eq
end RetainPacked2752.LaneFold
