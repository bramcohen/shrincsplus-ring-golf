import Mathlib.Algebra.BigOperators.Ring.Finset
import Uniform2754IncompleteD1Anchors

namespace Uniform2754.D1.Fresh
open Finset

/-- A term has a population-independent coefficient, a count immediately
before reset, and a number of lanes that stay busy across the reset. -/
structure Term where
  coefficient : ℚ
  previous : ℕ
  busy : ℕ

def Term.valid (c : ℕ) (w : Term) :=
  0 ≤ w.coefficient ∧ w.busy ≤ w.previous ∧ w.busy ≤ c

def Term.normalized (w : Term) (q : ℕ) :=
  w.coefficient * draw w.busy (w.previous - w.busy) q

def Term.amount (u : ℚ) (c : ℕ) (w : Term) (q : ℕ) :=
  w.coefficient * basis u q w.previous * draw w.busy (c-w.busy) q

theorem Term.factor (u : ℚ) (c : ℕ) (w : Term) (h : w.valid c) (q : ℕ) :
    w.amount u c q = basis u q c * w.normalized q := by
  unfold Term.amount Term.normalized draw
  rw [reset u q w.previous w.busy h.2.1,reset u q c w.busy h.2.2]
  ring

variable {I : Type} {s : Finset I} {w : I → Term} {c l q r : ℕ} {u L R : ℚ}

def population (u : ℚ) (c : ℕ) (s : Finset I) (w : I → Term) (q : ℕ) :=
  ∑ i ∈ s, (w i).amount u c q

theorem populationShape (ok : ∀ i ∈ s, (w i).valid c) :
    Shape c (fun q => ∑ i ∈ s, (w i).normalized q) := by
  apply Shape.sum s (fun i => (w i).normalized)
  intro i hi
  exact (drawShape _ (ok i hi).2.2).scale (ok i hi).1

theorem populationFactor (ok : ∀ i ∈ s, (w i).valid c) (u : ℚ) (q : ℕ) :
    population u c s w q = basis u q c * ∑ i ∈ s, (w i).normalized q := by
  rw [population,mul_sum]
  exact sum_congr rfl fun i hi => Term.factor u c (w i) (ok i hi) q

theorem populationBound (ok : ∀ i ∈ s, (w i).valid c) (hu : 1 < u)
    (hc : c ≤ q) (hl : l ≤ q) (hr : q ≤ r)
    (low : c ≤ l → l < r → population u c s w l ≤ L)
    (high : population u c s w r ≤ R) :
    population u c s w q ≤ basis u q c * envelope c l q r (L / basis u l c) (R / basis u r c) := by
  rw [populationFactor ok]
  apply priceBetween hu (populationShape ok) hc hl hr
  · intro h lt
    rw [←populationFactor ok]
    exact low h lt
  rwa [←populationFactor ok]

theorem populationUpper (ok : ∀ i ∈ s, (w i).valid c) (hu : 1 < u)
    (hc : c ≤ q) (hr : q ≤ r) (high : population u c s w r ≤ R) :
    population u c s w q ≤ basis u q c * (R / basis u r c) := by
  rw [populationFactor ok]
  apply priceUpper hu (populationShape ok) hc hr
  rwa [←populationFactor ok]

#print axioms populationBound
#print axioms populationUpper
end Uniform2754.D1.Fresh
