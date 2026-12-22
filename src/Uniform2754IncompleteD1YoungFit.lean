import Uniform2754IncompleteD1YoungMove

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def youngRange (k i : ℕ) (v : Move) :=
  i ≤ v.center ∧ v.center ≤ i+2 ∧ (v.check = .join → i+1 ≤ v.center) ∧
    (v.check = .old → i = k) ∧ v.shift ≤ k+98

theorem youngRangeOf {r : Row} {t i : ℕ} {s : State} {v : Move}
    (early : t ≠ r.last) (mem : v ∈ youngMoves r t s i) :
    youngRange s.center i v := by
  obtain ⟨mode,_,move⟩ := List.mem_flatMap.mp mem
  have extra : (mode == 2).toNat ≤ 1 := by cases mode == 2 <;> decide
  have rb : (rebate r t s && !s.pending).toNat ≤ 1 := by
    cases rebate r t s && !s.pending <;> decide
  simp only [youngMode,beq_eq_false_iff_ne.mpr early,Bool.false_or,Bool.false_eq_true,
    if_false,List.mem_append] at move
  rcases move with idle | fresh
  · split at idle
    · rw [List.mem_singleton] at idle
      subst v
      split <;> simp_all only [youngRange,Bool.and_eq_true,beq_iff_eq] <;>
        simp <;> omega
    contradiction
  simp only [youngDraw,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
  rcases fresh with (rfl|rfl|rfl) | pair
  · simp [youngRange]; omega
  · simp [youngRange]; omega
  · simp [youngRange]; omega
  split at pair
  · rw [List.mem_singleton] at pair
    subst v
    simp [youngRange]; omega
  contradiction

#print axioms youngRangeOf

theorem youngFit {r : Row} {t i : ℕ} {s : State} {v : Move}
    (early : t ≠ r.last) (mem : v ∈ youngMoves r t s i)
    (m : Marks) (bound : m.active.length ≤ i) :
    (updated t s m v).sort.active.length ≤ v.center := by
  obtain ⟨floor,_,join,old,_⟩ := youngRangeOf early mem
  simp only [Marks.sort,(List.mergeSort_perm _ _).length_eq,updated]
  cases c : v.check with
  | skip | leave => exact bound.trans floor
  | join =>
    simp only [Marks.update,List.length_cons]
    exact (Nat.succ_le_succ bound).trans (join c)
  | old =>
    have eq := old c
    simp only [Marks.update]
    split
    · exact bound.trans floor
    simp only [List.length_append,List.length_map,List.length_replicate]
    omega

#print axioms youngFit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
