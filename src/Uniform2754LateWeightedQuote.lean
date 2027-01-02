import Uniform2754LateWeightedMove

/-! The numerical recurrence does not need lane masks. Consume the rank
allowance once for every move, independently of the marked subset. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

open Rank

def bare (r : Row) (t : ℕ) (s : State) (w : Move) : State :=
  let flags := if t >= r.start && (w.extra || (t >= r.block && (s.center != 0 || w.fresh)))
    then s.flags ||| flag r t else s.flags
  ⟨w.center,s.count+w.added,w.pending,flags,s.group,{}⟩

def quoted (r : Row) (t : ℕ) (s : State) (run : ℕ) (F : State → ℕ → ℚ) (w : Move) :=
  (w.weight : ℚ) / 2^w.shift * (Rank.budget t run s.center (t == r.last) w *
    F (bare r t s w) (succRun t run s.center w))

def modes (s : State) := List.range (if s.pending then 3 else 1)

def quote (r : Row) (t : ℕ) (s : State) (run : ℕ) (F : State → ℕ → ℚ) (i : ℕ) :=
  if t == r.last && i != s.center then 0 else
    ((modes s).map fun mode =>
      ((moves r t s i 1 mode).map (quoted r t s run F)).sum).sum

def Covers (r : Row) (t : ℕ) (f : State → ℚ) (F : State → ℕ → ℚ) (u : State) :=
  if t = r.last+1 then ∀ run, f u ≤ F {u with marks := {}} run
  else ∀ v, Ready t v u → f u ≤ creditAt t v * F {u with marks := {}} v.run

variable {v : Rank.Node} {m : Marks} {s : State} {t : ℕ} {r : Row} {w : Move}
  {f : State → ℚ} {F : State → ℕ → ℚ}

theorem quoted_bound (cert : Certificate) (ht : t < 44)
    (ready : Ready t v s) (ok : Admissible v m s.center w.center w.check)
    (last : t = r.last → w.check = .old)
    (pair : w.pending → w.check = .skip)
    (pos : 0 ≤ F (bare r t s w) (succRun t v.run s.center w))
    (ih : Covers r (t+1) f F (target r t s (v.split m) w)) :
    reward rankPrice r t f s (v.split m) w ≤ creditAt t v * quoted r t s v.run F w := by
  have a := move_paid cert ht ready ok last pair
  dsimp only at a
  unfold reward amount quoted
  rw [mul_assoc, mul_left_comm (creditAt t v),←mul_assoc (creditAt t v)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nn : 0 ≤ multiplier rankPrice r t s (v.split m) w := by
    unfold multiplier
    dsimp only
    split <;> positivity
  unfold Covers at ih
  by_cases eq : t = r.last
  · rw [if_pos eq] at a
    rw [if_pos (by omega)] at ih
    exact (mul_le_mul_of_nonneg_left (ih (succRun t v.run s.center w)) nn).trans
      (mul_le_mul_of_nonneg_right a pos)
  · rw [if_neg eq] at a
    rw [if_neg (by omega)] at ih
    obtain ⟨z,hz,run,paid⟩ := a
    have h := mul_le_mul_of_nonneg_left (ih z hz) nn
    rw [run,←mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right paid pos)

#print axioms quoted_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
