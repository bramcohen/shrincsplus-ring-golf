import SourceLaneUnion2752

namespace RetainPacked2752.LaneFold
open Finset
set_option autoImplicit false

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

section
abbrev Plane := Nat → Nat → Nat

def fan (q : Nat) (w : State) (f : Plane) :=
  let n := q-w.k-w.x
  add (fun i => add (f i) (n-i+1)) (min 25 n+1)

def coldSum (q : Nat) (d : Fin 4) (w : State) (f : Plane) :=
  fan q w (fun i j => pay (cold q d w i j) (f i j))

variable (q : Nat) (d : Fin 4) (w : State)

theorem fan_add (f g : Plane) :
    fan q w (fun i j => f i j + g i j) = fan q w f + fan q w g := by
  simp only [fan, asSum, Finset.sum_add_distrib]

theorem cold_add (f g : Plane) :
    coldSum q d w (fun i j => f i j + g i j) =
      coldSum q d w f + coldSum q d w g := by
  simp only [coldSum, pay_mul, mul_add, fan_add]

theorem cold_zero : coldSum q d w (fun _ _ => 0) = 0 := by
  simp [coldSum, fan, pay_mul, asSum]

theorem cold_mul (a : Nat) (f : Plane) :
    pay a (coldSum q d w f) = coldSum q d w (fun i j => pay a (f i j)) := by
  simp only [coldSum, fan, pay_mul, asSum, Finset.mul_sum, mul_left_comm]

theorem cold_commute (f : Nat → Plane) (n : Nat) :
    add (fun s => coldSum q d w (f s)) n =
    coldSum q d w (fun i j => add (fun s => f s i j) n) := by
  induction n with
  | zero => simp only [add, cold_zero]
  | succ n ih => simp only [add, ih, cold_add]

def selected (ledger : List (List Nat)) (T : Tables) (i j : Nat) : Cells :=
  fun a v s m r => kernel q ledger T a m r (q-v.k) s v i j

theorem short_cold (ledger : List (List Nat)) (T : Tables) (s m r : Nat)
    (hq : q ≤ 28) (hw : w.k+w.x ≤ q) (hs : s ≤ w.k) :
    shortLanes q ledger T d w s m r =
      coldSum q d w (fun i j => selected q ledger T i j d (profile w) s m r) := by
  have cond : q ≤ 28 ∧ w.x ≤ q-w.k ∧ s+(q-w.k) ≤ q := by omega
  simp only [shortLanes, if_pos cond, state_eq, coldSum, fan, selected, profile]
end

section
variable (q : Nat) (ledger : List (List Nat)) (T : Tables)
variable (d : Fin 4) (inc fst : Bool) (w : State) (E L : Nat)

def activated (w : State) (E L : Nat) : State := {w with k := w.k+E+L}

def maskPlane (s m i j : Nat) :=
  lastMask 16 q (selected q ledger T i j) d inc fst (profile w) E L s m

theorem mask_cold (hq : q ≤ 28) (hw : w.k+E+L+w.x ≤ q)
    (s m : Nat) (hs : s ≤ w.k+E+L) :
    lastMask 16 q (shortLanes q ledger T) d inc fst w E L s m =
    coldSum q d (activated w E L) (maskPlane q ledger T d inc fst w E L s m) := by
  have h (r : Nat) := short_cold q d (activated w E L) ledger T s m r hq hw hs
  unfold activated at h
  unfold maskPlane
  simp only [lastMask, profile, h, cold_mul]
  split_ifs <;> first | rfl | exact (cold_zero ..).symm

def sector (s i j : Nat) :=
  add (fun m => maskPlane q ledger T d inc fst w E L s m i j) 16

theorem sector_cold (hq : q ≤ 28) (hw : w.k+E+L+w.x ≤ q)
    (s : Nat) (hs : s ≤ w.k+E+L) :
    add (lastMask 16 q (shortLanes q ledger T) d inc fst w E L s) 16 =
    coldSum q d (activated w E L) (sector q ledger T d inc fst w E L s) := by
  have e : lastMask 16 q (shortLanes q ledger T) d inc fst w E L s =
      fun m => coldSum q d (activated w E L) (maskPlane q ledger T d inc fst w E L s m) :=
    funext fun m => mask_cold q ledger T d inc fst w E L hq hw s m hs
  rw [e]
  exact cold_commute q d (activated w E L) (maskPlane q ledger T d inc fst w E L s) 16

def rowPlane (i j : Nat) :=
  applyState (fun v => lastRow 16 q (selected q ledger T i j) d inc fst v E L) (profile w)

theorem row_cold (hq : q ≤ 28) (hw : w.k+E+L+w.x ≤ q) :
    lastRow 16 q (shortLanes q ledger T) d inc fst w E L =
    coldSum q d (activated w E L) (rowPlane q ledger T d inc fst w E L) := by
  have e : lastRow 16 q (shortLanes q ledger T) d inc fst w E L =
      add (fun s => coldSum q d (activated w E L) (sector q ledger T d inc fst w E L s))
        (w.k+E+L+1) := by
    rw [lastRow, asSum, asSum]
    exact Finset.sum_congr rfl fun s hs =>
      sector_cold q ledger T d inc fst w E L hq hw s (Nat.le_of_lt_succ (mem_range.mp hs))
  rw [e, cold_commute]
  refine congrArg (coldSum q d (activated w E L)) ?_
  funext i j
  rw [rowPlane, state_eq] <;> rfl
end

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

end RetainPacked2752.LaneFold
