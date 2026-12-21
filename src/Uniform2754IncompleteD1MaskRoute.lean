import Uniform2754IncompleteD1QuietReward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def masked (s : State) (m : Marks) := {s with marks := m}

def partitionMarks (m : Marks) (h : ℕ) :=
  (splitMarks m.active).filter (fun part => part.active.length == h)

def routeMarks (phase bucket : ℕ) (check : Check) (m part : Marks) :=
  ({part with retired := part.retired ++ m.retired} : Marks).update bucket (2^phase) check

def maskRoutes (phase bucket h : ℕ) (check : Check) (m : Marks) :=
  (partitionMarks m h).map (routeMarks phase bucket check m)

theorem updateBucket (m : Marks) (center bit : ℕ) (check : Check) :
    m.update center bit check = m.update (min center 4) bit check := by
  by_cases h : center ≤ 4
  · rw [min_eq_left h]
  rw [min_eq_right (by omega : 4 ≤ center)]
  cases check <;> simp [Marks.update,show center > 3 by omega]

theorem maskedReset (s : State) (m : Marks) (r : Row) (t : ℕ) :
    (masked s m).reset r t = masked (s.reset r t) m := by
  unfold State.reset
  split <;> rfl

theorem maskedMoves (s : State) (m : Marks) (r : Row) (t i base mode : ℕ) :
    moves r t (masked s m) i base mode = moves r t s i base mode := by
  have act (next w : ℕ) : activate r t (masked s m) i next w = activate r t s i next w := by
    funext a
    rfl
  simp only [moves,act,show (masked s m).pending = s.pending from rfl,
    show (masked s m).center = s.center from rfl,
    show rebate r t (masked s m) = rebate r t s from rfl]

theorem routeUpdated (s : State) (m part : Marks) (t : ℕ) (v : Move) :
    updated t (masked s m) (quietMarks (masked s m) part) v =
      routeMarks (t%4) (min s.center 4) v.check m part := by
  rw [updated,updateBucket]
  rfl

theorem routeTarget (r : Row) (t : ℕ) (s : State) (m part : Marks) (v : Move) :
    target r t (masked s m) (quietMarks (masked s m) part) v =
      masked (target r t s {} v)
        (if closing r t then {} else (routeMarks (t%4) (min s.center 4) v.check m part).sort) := by
  simp only [target,routeUpdated]
  rfl

#print axioms routeTarget
#print axioms maskedReset
#print axioms maskedMoves
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
