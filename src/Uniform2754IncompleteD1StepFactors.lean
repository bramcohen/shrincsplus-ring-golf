import Uniform2754IncompleteD1ModeFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

variable {r : Row} {s : State} {c t : ℕ} {F : ℕ → State → ℚ}

def admissible (r : Row) (t : ℕ) (s : State) :=
  (t = r.start → s.busy ≤ s.count) ∧ (r.start < t → s.group = 7)

theorem noGroup (r : Row) (short : r.last ≤ 27) : r.grouped = false := by
  simp [Row.grouped,show (r.last == 32) = false by simp; omega,
    show (r.last == 33) = false by simp; omega]

theorem reset_eq (r : Row) (short : r.last ≤ 27) (t q : ℕ) (s : State) :
    s.reset (atLoad r q) t = s.reset r t := by
  unfold State.reset
  rw [noGroup r short,noGroup (atLoad r q) short]
  rfl

theorem resetFlat (short : r.last ≤ 27) (h : admissible r t s) :
    uniformAt r t (s.reset r t) ∧ (s.reset r t).count ≤ s.count := by
  unfold uniformAt State.reset
  rw [noGroup r short]
  split
  · rename_i eq
    exact ⟨Or.inr rfl,h.1 eq⟩
  · rename_i ne
    exact ⟨or_iff_not_imp_left.mpr (fun ge => h.2 (by omega)),le_rfl⟩

theorem stepFactor (h : represents r c F) (short : r.last ≤ 27)
    (valid : admissible r t s) (price : Price) :
    Factors r.width c s.count (fun q =>
      step price (atLoad r q) t (F q) s) := by
  let S := s.reset r t
  let anon := S.center - S.marks.active.length
  obtain ⟨flat,count⟩ := resetFlat short valid
  apply Factors.release (k:=S.count) _ count
  have ex (q : ℕ) := step_nested price (atLoad r q) t (F q) S s (reset_eq r short t q s)
  simp only [ex]
  apply Factors.list (splitMarks S.marks.active) (fun m q =>
    ((List.range (anon+1)).map fun a =>
      (choose anon a : ℚ) * afterThin price (atLoad r q) t (F q) S m a).sum)
  intro m _
  apply Factors.list (List.range (anon+1)) (fun a q =>
    (choose anon a : ℚ) * afterThin price (atLoad r q) t (F q) S m a)
  intro a _
  exact (thinFactor h flat price m a).scale (by positivity)

#print axioms stepFactor
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
