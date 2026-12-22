import Uniform2754LightShortCube
import Uniform2754LightThirdZero
import Uniform2754LightAgeLimit

/-! UNTESTED. The second cube cell from the dot alone. `shortDot` keeps only the dot test of `shortCell`, with
`narrowDot` on `secondSample`; for `s.q <= 28` and stage two ages summing to at most `4096` the folded age bound is
`age_guard_lt` (`n = 1`, `Sparse.fold_eq`), so `shortCell_eq_dot` equates the two (`shortSecond_eq`, `secondSample_eq` and
`narrowDot_eq` at `j = 2`). `shortDots_cube` is then `shortCells_cube` from dot cells alone. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def shortDot (s : Setup) (l i : Nat) :=
  let ab := Setup.age s.u 2
  let V := secondSample s s.q ab.1 ab.2
  (List.range (min (s.q-l-i) 9+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        decide (9 < l) ||
          decide (narrowDot V l i g F G (bounds (s.stage 2) l) + 2^500 ≤ large)

theorem shortCell_eq_dot (s : Setup) (hq : s.q ≤ 28)
    (hab : (Setup.age s.u 2).1 + (Setup.age s.u 2).2 ≤ 4096) (l i : Nat) :
    shortCell s l i = shortDot s l i := by
  have hfold : ∀ g F G, Sparse.fold (s.state 2) s.q (Setup.age s.u 2).1 (Setup.age s.u 2).2 1 l i g F G < large := by
    intro g F G
    rw [Sparse.fold_eq]
    exact age_guard_lt s 1 _ _ l i g F G hq hab
  simp only [shortCell, shortDot, shortSecond_eq, secondSample_eq, narrowDot_eq s 2 (by decide)]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro g hg
    apply List.all_eq_true.mpr
    intro F hF
    apply List.all_eq_true.mpr
    intro G hG
    have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h g hg) F hF) G hG
    simp only [Bool.and_eq_true] at e
    exact e.2
  · intro h
    apply List.all_eq_true.mpr
    intro g hg
    apply List.all_eq_true.mpr
    intro F hF
    apply List.all_eq_true.mpr
    intro G hG
    have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h g hg) F hF) G hG
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true (hfold g F G), e⟩

theorem shortDots_cube (s : Setup) (hq : s.q ≤ 28)
    (hab : (Setup.age s.u 2).1 + (Setup.age s.u 2).2 ≤ 4096)
    (h : (List.range (min s.q 9+1)).all (fun l =>
      (List.range (min (s.q-l) 9+1)).all (fun i => shortDot s l i)) = true) :
    cubeGuard s 2 (s.state 2) = true :=
  shortCells_cube s (by simpa only [shortCell_eq_dot s hq hab] using h)

#print axioms shortCell_eq_dot
#print axioms shortDots_cube
end WarmCore.Intake.Light.Stream
