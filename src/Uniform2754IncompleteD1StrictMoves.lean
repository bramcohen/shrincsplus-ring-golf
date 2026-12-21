import Uniform2754IncompleteD1SurvivorShift

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def strictMoves (r : Row) (t : ℕ) (s : State) :=
  if t == r.last && 0 != s.center then [] else
    (List.range (if s.pending then 3 else 1)).flatMap (moves r t s 0 1)

theorem strictReward (r : Row) (t : ℕ) (s : State) (f : State → ℚ) :
    closingValue r t f s 0 =
      ((strictMoves r t s).map (reward rankPrice r t f s s.marks)).sum := by
  rw [closingValue,strictMoves]
  split
  · rfl
  · rw [sum_bind]

theorem activeShiftCap {r : Row} {t next w : ℕ} {s : State} {a : Bool} {v : Move}
    (pos : 0 < s.center) (mem : v ∈ activate r t s 0 next w a) :
    v.shift ≤ s.center+51 := by
  unfold activate at mem
  simp only [beq_eq_false_iff_ne.mpr pos.ne,Bool.false_and,Bool.false_eq_true,if_false,
    List.append_nil] at mem
  split_ifs at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals have bit : (rebate r t s && !s.pending).toNat ≤ 1 := by cases (rebate r t s && !s.pending) <;> decide
  all_goals
    rcases mem with rfl|rfl|rfl <;> simp only <;> omega

theorem shiftCap {r : Row} {t : ℕ} {s : State} {v : Move} (pos : 0 < s.center)
    (mem : v ∈ strictMoves r t s) : v.shift ≤ s.center+51 := by
  by_cases endDate : t = r.last
  · simp [strictMoves,endDate,show 0 ≠ s.center from pos.ne] at mem
  simp only [strictMoves,beq_eq_false_iff_ne.mpr endDate,Bool.false_and,Bool.false_eq_true,
    if_false,List.mem_flatMap] at mem
  obtain ⟨mode,_,move⟩ := mem
  unfold moves at move
  simp only [beq_eq_false_iff_ne.mpr endDate,Bool.false_or,
    Bool.false_eq_true,if_false,List.mem_append,List.mem_flatMap] at move
  rcases move with idle|⟨a,_,active⟩
  · split at idle
    · rw [List.mem_singleton] at idle
      subst v
      change s.center+2 ≤ s.center+51
      omega
    · contradiction
  exact activeShiftCap pos active

#print axioms shiftCap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
