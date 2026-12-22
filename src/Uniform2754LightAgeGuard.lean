import Uniform2754LightAgeRank
import Uniform2754LightGuardCube

namespace WarmCore.Intake.Light.Stream
open Token

def tenGuard (s : Setup) (j : Nat) (W : Occupancy) :=
  let ab := Setup.age s.u j
  (List.range (min s.q 9+1)).all fun l =>
    (List.range (min (s.q-l) 9+1)).all fun i =>
      (List.range (min (s.q-l-i) 9+1)).all fun g =>
        (List.range (min i 1+1)).all fun F =>
          (List.range (min g 1+1)).all fun G =>
            decide (tenAge W s.q ab.1 ab.2 1 l i g F G < large) &&
              decide (narrowDot (tenSample W s.q ab.1 ab.2) l i g F G
                (bounds (s.stage j) l) + 2^500 ≤ large)

theorem cubeGuard_of_ten (s : Setup) (n : Nat) (hn : 1 < n)
    (h : tenGuard s (n+1) (s.state (n+1)) = true) :
    cubeGuard s (n+1) (s.state (n+1)) = true := by
  simp only [tenGuard, tenAge_eq s n hn, tenSample_eq s n hn, narrowDot_eq s (n+1) (by omega),
    skipDot_of _ (bigZero_sample _ (fun k i g c F G C hk => state_succ_big s n k i g c F G C hk)
      s.q (Setup.age s.u (n+1)).1 (Setup.age s.u (n+1)).2)] at h
  unfold cubeGuard
  apply List.all_eq_true.mpr
  intro l hl
  have lo : ¬9 < l := by
    have := List.mem_range.mp hl
    omega
  simpa only [decide_eq_false lo, Bool.false_or] using List.all_eq_true.mp h l hl

#print axioms cubeGuard_of_ten
end WarmCore.Intake.Light.Stream
