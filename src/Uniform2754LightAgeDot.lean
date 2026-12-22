import Uniform2754LightAgeCells
import Uniform2754LightAgeLimit

namespace WarmCore.Intake.Light.Stream
open Token

def ageDot (s : Setup) (j : Nat) (W : Occupancy) (l i g : Nat) :=
  let ab := Setup.age s.u j
  (List.range (min i 1+1)).all fun F =>
    (List.range (min g 1+1)).all fun G =>
      decide (narrowDot (tenSample W s.q ab.1 ab.2) l i g F G
        (bounds (s.stage j) l) + 2^500 ≤ large)

theorem ageCell_eq_dot (s : Setup) (n : Nat) (hn : 1 < n) (hq : s.q ≤ 28)
    (hab : (Setup.age s.u (n+1)).1 + (Setup.age s.u (n+1)).2 ≤ 4096)
    (W : Occupancy) (hw : W = s.state (n+1)) :
    ageCell s (n+1) W = ageDot s (n+1) W := by
  subst W
  funext l i g
  have h (F G : Nat) := age_guard_lt s n _ _ l i g F G hq hab
  simp only [ageCell, tenAge_eq s n hn, Sparse.fold_eq, h, decide_true, Bool.true_and, ageDot]

#print axioms ageCell_eq_dot
end WarmCore.Intake.Light.Stream
