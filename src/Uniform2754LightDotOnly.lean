import Uniform2754LightSquareZero

/-! UNTESTED. The stage one square from the dot conjunct alone. `fastGuardDot` keeps only the dot test of `fastGuardZero`;
given `AgeBound s`, the bound `s.state 1 l i g 0 F 0 0 * (a + b*1)^(q-(l+i+g)) < large` for every cell (the unfolded first
stage age check, which a general bound such as `age_guard_lt` supplies), `fastGuardZero_eq_dot` equates the two, and
`squareDot_test` gives `s.test 1 = true` from `squareDot s = true`. A concrete load then evaluates only dot cells.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def AgeBound (s : Setup) : Prop :=
  ∀ l i g F, s.state 1 l i g 0 F 0 0 * ((Setup.age s.u 1).1 + (Setup.age s.u 1).2*1)^(s.q-(l+i+g)) < large

def fastGuardDot (s : Setup) (l i : Nat) :=
  let a := (Setup.age s.u 1).1
  let b := (Setup.age s.u 1).2
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      decide (9 < l) ||
        decide (skipDot (fastSample s a b) l i g F 0 (bounds (s.stage 1) l) + 2^500 ≤ large)

theorem fastGuardZero_eq_dot (s : Setup) (h : AgeBound s) (l i : Nat) :
    fastGuardZero s l i = fastGuardDot s l i := by
  dsimp only [fastGuardZero, fastGuardDot]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hz
    apply List.all_eq_true.mpr
    intro g hg
    apply List.all_eq_true.mpr
    intro F hF
    have e := List.all_eq_true.mp (List.all_eq_true.mp hz g hg) F hF
    simp only [Bool.and_eq_true] at e
    exact e.2
  · intro hd
    apply List.all_eq_true.mpr
    intro g hg
    apply List.all_eq_true.mpr
    intro F hF
    have e := List.all_eq_true.mp (List.all_eq_true.mp hd g hg) F hF
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true (h l i g F), e⟩

def squareDot (s : Setup) : Bool :=
  (List.range (min s.q 9 + 1)).all fun l =>
    (List.range (min (s.q-l) 9 + 1)).all fun i => fastGuardDot s l i

theorem squareDot_test (s : Setup) (h : AgeBound s) (hd : squareDot s = true) : s.test 1 = true := by
  apply squareZero_test
  have e : squareZero s = squareDot s := by
    simp only [squareZero, squareDot, fastGuardZero_eq_dot s h]
  rw [e]
  exact hd

#print axioms fastGuardZero_eq_dot
#print axioms squareDot_test
end WarmCore.Intake.Light.Stream
