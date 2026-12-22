import Uniform2754LightSecondClip
import Uniform2754LightGuardCube

namespace WarmCore.Intake.Light.Stream
open Token

def shortCell (s : Setup) (l i : Nat) :=
  let ab := Setup.age s.u 2
  let W := shortSecond s
  (List.range (min (s.q-l-i) 9+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        decide (Sparse.fold W s.q ab.1 ab.2 1 l i g F G < large) &&
          (decide (9 < l) ||
            decide (skipDot (Sparse.sample W s.q ab.1 ab.2) l i g F G
              (bounds (s.stage 2) l) + 2^500 ≤ large))

theorem shortCell_of_guard (s : Setup) (l i : Nat)
    (h : guardSkip s 2 (secondSlots s) l i = true) : shortCell s l i = true := by
  simp only [shortCell, shortSecond_eq]
  simp only [guardSkip, secondSlots_eq] at h
  apply List.all_eq_true.mpr
  intro g hg
  have := List.mem_range.mp hg
  exact List.all_eq_true.mp h g (List.mem_range.mpr (by omega))

theorem shortCells_cube (s : Setup)
    (h : (List.range (min s.q 9+1)).all (fun l =>
      (List.range (min (s.q-l) 9+1)).all (fun i => shortCell s l i)) = true) :
    cubeGuard s 2 (s.state 2) = true := by
  simp only [shortCell, shortSecond_eq,
    skipDot_of _ (bigZero_sample _ (fun k i g c F G C hk => state_succ_big s 1 k i g c F G C hk)
      s.q (Setup.age s.u 2).1 (Setup.age s.u 2).2)] at h
  exact h

#print axioms shortCell_of_guard
#print axioms shortCells_cube
end WarmCore.Intake.Light.Stream
