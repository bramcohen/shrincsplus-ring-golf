import Uniform2754IncompleteD1CloseStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def addCenters (j : ℕ) (v : Move) := {v with center := j + v.center}

def addState (j : ℕ) (s : State) := {s with center := j + s.center}

theorem activateShift {s : State} {j : ℕ} (hj : j < s.center)
    (r : Row) (t next w : ℕ) (a : Bool) :
    activate r t s j (j+next) w a = (activate r t s 0 next w a).map (addCenters j) := by
  have h0 : 0 ≠ s.center := by omega
  simp only [activate,beq_eq_false_iff_ne.mpr hj.ne,beq_eq_false_iff_ne.mpr h0,
    Bool.false_and,Bool.false_eq_true,if_false,List.append_nil]
  split_ifs <;> simp [addCenters,Nat.add_assoc]

theorem movesShift {s : State} {j : ℕ} (hj : j < s.center)
    (r : Row) (t base mode : ℕ) :
    moves r t s j base mode = (moves r t s 0 base mode).map (addCenters j) := by
  have h0 : 0 ≠ s.center := by omega
  simp only [moves,beq_eq_false_iff_ne.mpr hj.ne,beq_eq_false_iff_ne.mpr h0,
    Bool.and_false,Bool.or_false,Nat.zero_add]
  split
  · split <;> rfl
  rw [List.map_append]
  congr 1
  · split <;> rfl
  rw [List.map_flatMap]
  apply congrArg (fun g => List.flatMap g [false,true])
  funext a
  exact activateShift hj _ _ _ _ _

theorem rewardShift (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (s : State) (m : Marks) (j : ℕ) (v : Move) :
    reward price r t f s m (addCenters j v) =
      reward price r t (fun y => f (addState j y)) s m v := by rfl

theorem closingShift {s : State} {j : ℕ} (hj : j < s.center)
    (r : Row) (t : ℕ) (f : State → ℚ) :
    closingValue r t f s j = closingValue r t (fun y => f (addState j y)) s 0 := by
  have h0 : 0 ≠ s.center := by omega
  simp only [closingValue,bne_iff_ne.mpr hj.ne,bne_iff_ne.mpr h0]
  split
  · rfl
  apply congrArg List.sum
  apply List.map_congr_left
  intro mode _
  rw [movesShift hj,List.map_map]
  rfl

#print axioms closingShift
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
