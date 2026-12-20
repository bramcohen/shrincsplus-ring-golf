import Uniform2754CarrierRawRow

/-! Keep the evaluation proof abstract when assembling many large literal menus. -/
namespace Uniform2754.CarrierDerivative
open Finset CarrierRawMenu
noncomputable section

structure Checked where
  input : Input
  run : ℕ → ℕ → ℕ
  valid : ∀ v x, run v x = ∑ l ∈ range 29, input.price v l * x^l

def checkedMenu (seed : List ℕ) (fs : List Slot) (a e : ℕ) (run : ℕ → ℕ → ℕ)
    (h : ∀ v x, run v x = ∑ l ∈ range 29, bucket (paths fs a) (v+e) e l * x^l) :
    Checked := ⟨⟨seed,fs,a,e⟩,run,h⟩

def checkedEval (x v : ℕ) : List Checked → ℕ
  | [] => 0
  | c::cs => horner x c.input.seed * c.run v (x*256) + checkedEval x v cs

theorem checked_eq (cs : List Checked) (x v : ℕ) :
    checkedEval x v cs = rowEval x v (cs.map Checked.input) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [checkedEval,List.map_cons,rowEval,ih,c.valid]

theorem checked_bound {H B b q : ℕ} (cs : List Checked) (hb : b ≤ H)
    (cap : ∀ v, v ≤ b → checkedEval 1 v cs < B)
    (paid : readAt H B (fun v => checkedEval B v cs) b ≤ q) :
    (H.factorial : ℚ) * 256^H *
      (∑ v ∈ range (b+1), charge H v (b-v) (cs.map Checked.input)) ≤ q := by
  simp only [checked_eq] at cap paid
  exact row_bound _ hb cap paid

#print axioms checked_bound
end
end Uniform2754.CarrierDerivative
