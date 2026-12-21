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

theorem noGroup (r : Row) (short : r.last ≤ 27) (hq : r.lanes ≤ 28) : r.grouped = false := by
  simp [Row.grouped]
  omega

theorem reset_eq (r : Row) (short : r.last ≤ 27) (t q : ℕ) (hq : q ≤ 28) (s : State) :
    s.reset (atLoad r q) t = s.reset (atLoad r 0) t := by
  unfold State.reset
  rw [noGroup (atLoad r q) short hq,noGroup (atLoad r 0) short (Nat.zero_le 28)]
  rfl

theorem resetFlat (short : r.last ≤ 27) (h : admissible r t s) :
    uniformAt r t (s.reset (atLoad r 0) t) ∧ (s.reset (atLoad r 0) t).count ≤ s.count := by
  unfold uniformAt State.reset
  rw [noGroup (atLoad r 0) short (Nat.zero_le 28)]
  change (t < r.start ∨ (if t = r.start then {s with count := s.busy, group := 7} else s).group = 7) ∧
    (if t = r.start then {s with count := s.busy, group := 7} else s).count ≤ s.count
  split
  · rename_i eq
    exact ⟨Or.inr rfl,h.1 eq⟩
  · rename_i ne
    exact ⟨or_iff_not_imp_left.mpr (fun ge => h.2 (by omega)),le_rfl⟩

theorem stepFactor (h : represents r c F) (short : r.last ≤ 27)
    (valid : admissible r t s) (price : Price) :
    Factors r.width c s.count (fun q =>
      step price (atLoad r q) t (F q) s) := by
  let S := s.reset (atLoad r 0) t
  let anon := S.center - S.marks.active.length
  obtain ⟨flat,count⟩ := resetFlat short valid
  apply Factors.release (k:=S.count) _ count
  refine Factors.agree (f:=fun q =>
    ((splitMarks S.marks.active).map fun m =>
      ((List.range (anon+1)).map fun a =>
        (choose anon a : ℚ) * afterThin price (atLoad r q) t (F q) S m a).sum).sum) ?_
    (fun q hq => (step_nested price (atLoad r q) t (F q) S s (reset_eq r short t q hq s)).symm)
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
