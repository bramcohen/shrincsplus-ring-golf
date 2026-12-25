import Uniform2754ChainServiceNewLines

/-! Offset version of the line check (CHECKLIST 1.3a, "Lean for the child repair": `Line.check`
assumes offset zero).  `Line.checkOff l m k` checks node `i` against the tangent line shifted by
the offset `k i`: `g i * scale + slope * m * k i ≤ intercept + pairs i * slope`.  With `k = 0`
it is `Line.check`. -/
section
namespace Uniform2753.Service.Fee
open ShrincsGolfCandidate.Match Finset BigOperators
open Alias29.SearchCost (S S_pos Pl Sq Ky grid grid_ok cost)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

/-- `l.checkOff m k n q`: the nodes of `q`, starting at index `n`, lie below the line shifted by
`m * k i` pairs at index `i`. -/
def Line.checkOff (l : Line) (m : ℕ) (k : ℕ → ℕ) : ℕ → Pl → Bool
  | _, .nil => true
  | n, .cons p g t =>
      Nat.ble (g*l.scale + l.slope*m*(k n)) (l.intercept+p*l.slope) && l.checkOff m k (n+1) t

/-- At offset zero the shifted check is `Line.check`. -/
theorem Line.checkOff_zero (l : Line) (m : ℕ) (n : ℕ) (q : Pl) :
    l.checkOff m (fun _ => 0) n q = l.check q := by
  induction q generalizing n with
  | nil => rfl
  | cons p g t ih => simp [checkOff, check, ih]

theorem Line.majorantOff (l : Line) (pos : 0 < l.scale) (m : ℕ) (k : ℕ → ℕ) {E : ℕ}
    {g : ℕ → ℝ} {q : Pl} {n : ℕ} (sq : Sq Nat.mul E g n q) (test : l.checkOff m k n q = true) :
    ∀ i, n ≤ i → i ≤ E → g i ≤ l.f ((pairs i : ℝ) - (m:ℝ) * (k i : ℝ)) := by
  induction q generalizing n with
  | nil => rw [Sq] at sq; intro i a b; omega
  | cons p y t ih =>
    rw [Sq] at sq
    rw [checkOff, Bool.and_eq_true] at test
    intro i a b
    rcases a.eq_or_lt with eq | lt
    · subst i
      have ep : p = pairs n := sq.2.1
      have r : y*l.scale + l.slope*m*(k n) ≤ l.intercept+p*l.slope :=
        Nat.le_of_ble_eq_true test.1
      have er : (y:ℝ)*l.scale + (l.slope:ℝ)*m*(k n) ≤ (l.intercept:ℝ)+(p:ℝ)*l.slope := by
        exact_mod_cast r
      have sp := S_pos
      have hp : 0 < (l.scale:ℝ) := by positivity
      have hD : 0 < (S:ℝ) * l.scale := by positivity
      rw [ep] at er
      have h1 : g n * S * l.scale ≤ (y:ℝ) * l.scale :=
        mul_le_mul_of_nonneg_right sq.2.2.1 hp.le
      have key : g n * ((S:ℝ) * l.scale) ≤
          (l.intercept:ℝ) + (l.slope:ℝ) * ((pairs n : ℝ) - (m:ℝ) * (k n : ℝ)) := by
        linarith only [h1, er]
      have h2 : g n ≤ ((l.intercept:ℝ) + (l.slope:ℝ) * ((pairs n : ℝ) - (m:ℝ) * (k n : ℝ))) /
          ((S:ℝ) * l.scale) := by
        rw [le_div_iff₀ hD]
        exact key
      refine h2.trans (le_of_eq ?_)
      unfold Line.f
      ring
    · exact ih sq.2.2.2 test.2 i lt b

/-- At offset zero `majorantOff` is the statement of `Line.majorant`. -/
theorem Line.majorant_of_off (l : Line) (pos : 0 < l.scale) {E : ℕ} {g : ℕ → ℝ} {q : Pl}
    {n : ℕ} (sq : Sq Nat.mul E g n q) (test : l.check q = true) :
    ∀ i, n ≤ i → i ≤ E → g i ≤ l.f (pairs i) := by
  intro i a b
  have h := l.majorantOff pos 0 (fun _ => 0) sq (by rw [checkOff_zero]; exact test) i a b
  simpa using h

#print axioms Line.majorantOff
end
end Uniform2753.Service.Fee
end
