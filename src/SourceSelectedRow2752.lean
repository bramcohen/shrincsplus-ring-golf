import SourceColdSum2752

/-! SourceLean2752.md, Select hot rows before the two cold sums. -/
namespace RetainPacked2752.LaneFold
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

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

#print axioms mask_cold
#print axioms sector_cold
#print axioms row_cold
end RetainPacked2752.LaneFold
