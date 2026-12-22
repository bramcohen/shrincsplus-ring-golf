import Uniform2754IncompleteD1ChoiceData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x x' : Ticket}
variable {y y' : Fin n → Ticket} {b b' : Trace n j} {c : Choice n}

theorem sameAction (p : Event.turn x t = Event.turn x' t)
    (m : matchesChoice k t x y b c) (m' : matchesChoice k t x' y' b' c) :
    atTime b t = atTime b' t := by
  cases c with
  | idle => exact Eq.trans m (Eq.symm m')
  | single i v far => exact m.1.trans m'.1.symm
  | pair i o =>
    obtain ⟨l,h,a,d⟩ := m
    obtain ⟨l',h',a',d'⟩ := m'
    rw [p] at a d
    have eq : l = l' := by
      funext e
      by_cases he : e = Event.turn x' t
      · rw [he,a,a']
      have other : e = !(Event.turn x' t) := by
        revert he
        cases e <;> cases Event.turn x' t <;> decide
      rw [other,d,d']
    rw [h,h',eq]

theorem extendAgrees {a : Trace n j} (h : agrees t a b) (h' : agrees t a b')
    (eq : atTime b t = atTime b' t) : agrees (t+1) b b' := by
  intro i hi
  by_cases e : i.val = t
  · subst t
    have same : some (b i) = some (b' i) := by
      simpa [atTime,i.isLt] using congrArg some eq
    exact Option.some.inj same
  exact (h i (by omega)).symm.trans (h' i (by omega))

theorem nextAgrees {a : Trace n j} (h : agrees t a b) (h' : agrees (t+1) b b') :
    agrees t a b' ∧ atTime b t = atTime b' t := by
  refine ⟨fun i hi => (h i hi).trans (h' i (by omega)),?_⟩
  unfold atTime
  split
  · exact h' _ (by simp)
  rfl

#print axioms sameAction
#print axioms extendAgrees
#print axioms nextAgrees
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
