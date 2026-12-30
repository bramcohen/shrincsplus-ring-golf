import Uniform2752InteriorHistoryTrace
import Uniform2752InteriorBandPhysicalStep

/-! The terminal address correction is invisible on admissible
traces and on all row contributions with nonzero weight. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Uniform2752InteriorBandTargets Uniform2752InteriorBandValue

variable {k : Fin 3} {q : ℕ}

theorem last_change (x : Desc k q) : (change x 11).val = 0 := by
  have j := x.date.isLt
  unfold change
  dsimp only
  split
  · cases e : x.compulsoryArr with
    | none =>
      rw [dif_neg (by omega)]
      rfl
    | some p =>
      obtain ⟨t,l⟩ := p
      have lt := t.isLt
      rw [dif_neg (by omega)]
      rfl
  · rfl

theorem quiet_flag (x : Desc k q) (n : ℕ) (late : 9 ≤ n) :
    (flag x (n+1)).val = 2 * (flag x n).val % 8 := by
  change (2 * (flag x n).val + sideBit x n) % 8 = _
  have side : sideBit x n = 0 := dif_neg (not_lt.mpr late)
  rw [side,Nat.add_zero]

theorem last_flag (x : Desc k q) : (flag x 11).val = 0 ∨ (flag x 11).val = 4 := by
  rw [quiet_flag x 10 (by decide),quiet_flag x 9 (by decide)]
  omega

theorem trace_end (x : Desc k q) (c : Case) (small : (x.blockCenters 11).val ≤ 12) :
    goodEnd ((trace c x).2 (Fin.last 10)) := by
  exact ⟨last_change x,last_flag x,small,rfl⟩

def raw (_ : ℕ) (s : State) : Address := ⟨s.1.val,s.2.1.val,s.2.2.1.val⟩

variable {w : State → ℚ} {b : ℕ}

theorem addr_live (support : b+1 = 11 → ∀ x, w x ≠ 0 → goodEnd x)
    {x : State} (nz : w x ≠ 0) : addr (b+1) x = raw (b+1) x :=
  if_neg (fun h => h.2 (support h.1 x nz))

theorem side_unchanged (support : b+1 = 11 → ∀ x, w x ≠ 0 → goodEnd x)
    (side : State → Bool) (admitAt : State → Prop) (j : ℕ) (m t : Bool) :
    sideCost addr b side w admitAt j m t = sideCost raw b side w admitAt j m t := by
  rw [sideCost,sideCost,sum_filter,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases nz : w x = 0
  · simp [nz]
  · simp only [bucket,addr_live support nz]

def terminal_step {phys : PhysicalRow} {p : Inputs} {c : ℕ} {fi : FlagIn} {op : Op}
    {W : QFlags} {admitAt : State → Prop}
    (support : b+1 = 11 → ∀ x, w x ≠ 0 → goodEnd x)
    (step : PhysicalStep phys p raw b c fi op W w admitAt) :
    PhysicalStep phys p addr b c fi op W w admitAt where
  mode := step.mode
  stored := step.stored
  side := step.side
  nn := step.nn
  cost j m := by
    unfold sidePair
    rw [side_unchanged support,side_unchanged support]
    exact step.cost j m
  link x nz := by
    rw [addr_live support nz]
    exact step.link x nz

#print axioms last_change
#print axioms quiet_flag
#print axioms last_flag
#print axioms trace_end
#print axioms addr_live
#print axioms side_unchanged
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
