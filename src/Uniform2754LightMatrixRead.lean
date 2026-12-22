import Uniform2754LightMatrixChecks
import Uniform2754LightModeShare
import Uniform2754LightBroadShare

/-! UNTESTED. Split verification suffices for all three readers. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightMode

theorem six_read {M : Bank} {u b e l : Nat} {h : Bool} (ok : six M u b e l h = true)
    (i : Bool) (t : Fin 4) (live : ¬ (i = true ∧ t.val < 2)) :
    M e l (index i h t) = value u b e l i h t := by
  simp only [six, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,b0⟩,c⟩,d⟩,f⟩,g⟩ := ok
  cases i
  · have tags : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases tags with rfl | rfl | rfl | rfl
    · exact a
    · exact b0
    · exact c
    · exact d
  · have hi : 2 ≤ t.val := Nat.le_of_not_gt fun lt => live ⟨rfl,lt⟩
    have tags : t = 2 ∨ t = 3 := by omega
    rcases tags with rfl | rfl
    · exact f
    · exact g

theorem continuation_eq {M : Bank} {u b e l : Nat} (ok : splitCheck M u b e l = true)
    (i h : Bool) (t : Fin 4) : continuation M i e l h t = value u b e l i h t := by
  unfold continuation
  split
  · rename_i zero
    obtain ⟨rfl, lt⟩ := zero
    unfold value
    split
    · exact (modeMatrixN_true _ _ _ _ _ _ _ _ _ _ lt).symm
    · exact (broad_low _ _ _ _ _ _ _ _ _ _ lt).symm
  · rename_i live
    rw [six_read (side_checked ok h) i t live]
    unfold value side
    by_cases small : e+l ≤ 5
    · simp only [if_pos small]
    · simp only [if_neg small]
      exact (broad_seen _ _ _ _ _ _ _ _ _ _).symm

theorem ticket_eq {M : Bank} {u b e l : Nat} (ok : splitCheck M u b e l = true)
    (h : Bool) (t : Fin 4) :
    ticket M e l h t =
      if e+l ≤ 5 then
        modeMatrixN u b e l (2^512) (2^14848) (28-e-l) false false h t.val
      else broadMatrixN u b e l (2^768) (2^22272) (28-e-l) false false h t.val := by
  rw [ticket, continuation_eq ok, value]
  by_cases small : e+l ≤ 5
  · simp only [if_pos small, modeMatrixN_unseen]
  · simp only [if_neg small, broad_ticket, broad_seen]

#print axioms continuation_eq
#print axioms ticket_eq
end Uniform2754.LightMatrixBank
