import SourceLaneUnion2752

/-! SourceLean2752.md, Select hot rows before the two cold sums. -/
namespace RetainPacked2752.LaneFold
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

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

#print axioms fan_add
#print axioms cold_add
#print axioms cold_zero
#print axioms cold_mul
#print axioms cold_commute
#print axioms short_cold
end RetainPacked2752.LaneFold
