import Uniform2752InteriorBandParallel
import Uniform2752InteriorFoldRecur

/-! A grouped row certificate for the marked path sum. A concrete
state can carry extra history. The row and response only need to
identify an upper bound on the next continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J]

structure Row (X J : Type) where
  row : X → J
  side : X → Bool
  scale : X → ℚ
  V : J → Bool → ℚ
  E : J → Bool → ℚ
  allow : J → Bool → Allowance
  V0 : ∀ j b, 0 ≤ V j b
  E0 : ∀ j b, 0 ≤ E j b

namespace Row
variable (r : Row X J)

def step (w : X → ℚ) (m : X → Prop) : Step X J where
  row := r.row
  marked x := decide (m x)
  side := r.side
  w x := w x * r.scale x

def total := ∑ j, ((r.allow j false).eval (r.V j false) (r.V j true) +
  (r.allow j true).eval (r.V j false) (r.V j true))

def markedTotal := ∑ j, ((r.allow j false).eval (r.E j false) (r.E j true) +
  (r.allow j true).eval (r.V j false) (r.V j true))

structure Check (w : X → ℚ) (m : X → Prop) (v e : X → ℚ) (a b : ℚ) : Prop where
  fit : ∀ j t, Fits ((r.step w m).pair j t) (r.allow j t)
  nextV : ∀ x, w x ≠ 0 → v x ≤ r.scale x * r.V (r.row x) (r.side x)
  nextE : ∀ x, w x ≠ 0 → e x ≤ r.scale x * r.E (r.row x) (r.side x)
  full : r.total ≤ a
  admitted : r.markedTotal ≤ b

theorem local_bound {w : X → ℚ} {m : X → Prop} {v e : X → ℚ} {a b : ℚ}
    (hw : ∀ x, 0 ≤ w x) (h : r.Check w m v e a b) :
    (∑ x, w x * v x) ≤ a ∧ (∑ x, w x * (if m x then v x else e x)) ≤ b := by
  have pair := (r.step w m).response r.V r.E r.V0 r.E0 r.allow h.fit
  constructor
  · refine le_trans (sum_le_sum fun x _ => ?_) (pair.1.trans h.full)
    simp only [step,mul_assoc]
    by_cases z : w x = 0
    · simp [z]
    exact mul_le_mul_of_nonneg_left (h.nextV x z) (hw x)
  refine le_trans (sum_le_sum fun x _ => ?_) (pair.2.trans h.admitted)
  simp only [step,mul_assoc,decide_eq_true_eq]
  by_cases z : w x = 0
  · simp [z]
  split
  · exact mul_le_mul_of_nonneg_left (h.nextV x z) (hw x)
  exact mul_le_mul_of_nonneg_left (h.nextE x z) (hw x)

theorem marked_bound (w : ℕ → X → X → ℚ) (m : ℕ → X → X → Prop) (t : X → ℚ) (n : ℕ)
    (v e : ℕ → X → ℚ) (hw : ∀ L s x, L < n → 0 ≤ w L s x)
    (ht : ∀ s, t s ≤ v n s) (hz : ∀ s, 0 ≤ e n s)
    (rows : ∀ L, L < n → ∀ s, ∃ a : Row X J,
      a.Check (w L s) (m L s) (v (L+1)) (e (L+1)) (v L s) (e L s))
    (init : X → ℚ) (hi : ∀ s, 0 ≤ init s) :
    ∑ s, init s * InteriorFoldRecur.markSum w m t 0 n s ≤ ∑ s, init s * e 0 s := by
  refine InteriorFoldRecur.entry_bound w m t n v e hw ht hz ?_ ?_ init hi
  · intro L hL s
    obtain ⟨a,h⟩ := rows L hL s
    exact (a.local_bound (fun x => hw L s x hL) h).1
  intro L hL s
  obtain ⟨a,h⟩ := rows L hL s
  exact (a.local_bound (fun x => hw L s x hL) h).2

#print axioms marked_bound
end Row
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
