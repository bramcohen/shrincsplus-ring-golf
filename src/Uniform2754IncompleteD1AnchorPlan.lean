import Mathlib.Algebra.BigOperators.Ring.Finset
import Uniform2754IncompleteD1Anchors
namespace Uniform2754.D1.Fresh
section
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
end
section
/-- Extra anchors in addition to the full population 28, in three width
blocks of 27 dates numbered 1 through 27. -/
def extras : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [],
   [], [], [], [], [14, 21, 25], [14, 21, 25], [16, 23], [14, 20, 24], [13, 18, 22, 25],
   [14, 19, 22, 25], [14, 20, 24], [13, 18, 22, 25], [14, 19, 22, 25], [13, 17, 20, 22, 24, 26], [14, 19, 22, 25], [15, 20, 24], [16, 22], [16, 22],
   [], [], [], [], [], [], [], [], [],
   [], [], [], [], [19], [19], [19], [19], [17, 24],
   [17, 24], [16, 23], [16, 23], [17, 23], [16, 21, 25], [17, 23], [20], [20], [20],
   [], [], [], [], [], [], [], [], [],
   [], [], [], [], [], [], [], [], [],
   [], [], [], [], [], [], [], [], []]

def plan (j : Fin 44) (k : Fin 3) := extras.getD (27*k.val + (j.val-1)) []

theorem planCount :
    extras.length = 81 ∧ (extras.map (fun l => l.length + 1)).sum = 150 ∧
      ∀ l ∈ extras, l.Nodup ∧ ∀ q ∈ l, 4 ≤ q ∧ q < 28 := by decide +kernel

theorem anchorLoad : ∀ j : Fin 44, ∀ k : Fin 3, ∀ a ∈ 28::plan j k, a ≤ 28 := by
  decide +kernel

def bracket (q : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,28)
  | a::as => if q ≤ a then (0,a) else
    let p := bracket q as
    (max a p.1,p.2)

theorem bracketSpec (q : ℕ) (le : q ≤ 28) (l : List ℕ) :
    let p := bracket q l
    p.1 ≤ q ∧ q ≤ p.2 ∧ (p.1 = 0 ∨ p.1 ∈ l) ∧ p.2 ∈ 28::l := by
  induction l with
  | nil => simp [bracket,le]
  | cons a l ih =>
    dsimp only at *
    rw [bracket]
    split
    · rename_i h
      simp [h]
    · rename_i h
      obtain ⟨lo,hi,left,right⟩ := ih
      dsimp only
      refine ⟨max_le (by omega) lo,hi,?_,?_⟩
      · rcases max_choice a (bracket q l).1 with e|e
        · exact .inr (e.symm ▸ List.mem_cons_self)
        rw [e]
        exact left.imp_right (List.mem_cons_of_mem a)
      · rcases List.mem_cons.mp right with e|e
        · simp [e]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
end
end Uniform2754.D1.Fresh
