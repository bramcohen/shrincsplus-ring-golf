import Uniform2752LargeSweepEntries
import Uniform2752LargeSweepRefined
import Uniform2752LargeSweepIndex
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

variable {X Y : Type} [Fintype Y]

theorem fixed_factor (g : X → ℚ) {n : ℕ} (B : Fin n → Refined X Y)
    (s : Fin (n+1) → X) (t : Trace X n) (y : Fin n → Y)
    (next : ∀ b, s b.succ = (t b).1) :
    fixedMass g B (s 0) t y = g (s (Fin.last n)) *
      ∏ b, (B b).part (s b.castSucc) (t b).1 (t b).2 (y b) := by
  induction n with
  | zero => simp [fixedMass]
  | succ n ih =>
    have step := ih (fun b => B b.succ) (fun b => s b.succ)
      (fun b => t b.succ) (fun b => y b.succ) (fun b => next b.succ)
    rw [next 0] at step
    rw [fixedMass,step,Fin.prod_univ_succ,← mul_assoc,← mul_assoc]
    rw [mul_comm ((B 0).part _ _ _ _)]
    rfl

abbrev ArrivalProfile := Fin 11 → Fin 15

def validProfile (k : Fin 3) (h : History) (y : ArrivalProfile) : Prop :=
  ∀ b, feasible b (previousCount h b) (h.2 b).1 (y b) ∧
    exitIndex k b (previousCount h b) (h.2 b).1 (y b) = (h.2 b).2

def state (h : History) (b : Fin 12) : Fin 30 :=
  if hz : b.val = 0 then h.1 else (h.2 ⟨b.val-1,by omega⟩).1

theorem state_next (h : History) (b : Fin 11) :
    state h b.succ = (h.2 b).1 := by simp [state]

theorem state_prev (h : History) (b : Fin 11) :
    state h b.castSucc = previousCount h b := by rfl

open scoped Classical in
def Words.refineBlock {X : Type} (w : Words X) (k : Fin 3) (b : Fin 11) :
    Refined (Fin 30) (Fin 15) where
  block := w.block k b
  part c h d m := if feasible b c h m ∧ exitIndex k b c h m = d then w.entry c h m else 0
  total _ _ _ := rfl

theorem word_product {X : Type} (k : Fin 3) (w : Fin 11 → Words X)
    (g : Fin 30 → ℚ) (h : History) (y : ArrivalProfile) (hy : validProfile k h y) :
    fixedMass g (fun b => (w b).refineBlock k b) h.1 h.2 y =
      g (h.2 10).1 * ∏ b, (w b).entry (previousCount h b) (h.2 b).1 (y b) := by
  refine (fixed_factor g (fun b => (w b).refineBlock k b) (state h) h.2 y (state_next h)).trans ?_
  apply congrArg (g (h.2 10).1 * ·)
  refine prod_congr rfl fun b _ => ?_
  rw [state_prev]
  exact if_pos (hy b)

theorem invalid_zero {X : Type} (k : Fin 3) (w : Fin 11 → Words X)
    (g : Fin 30 → ℚ) (h : History) (y : ArrivalProfile) (hy : ¬ validProfile k h y) :
    fixedMass g (fun b => (w b).refineBlock k b) h.1 h.2 y = 0 := by
  refine (fixed_factor g (fun b => (w b).refineBlock k b) (state h) h.2 y (state_next h)).trans ?_
  obtain ⟨b,hb⟩ := not_forall.mp hy
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ b)
  rw [state_prev]
  exact if_neg hb

#print axioms word_product
#print axioms invalid_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
