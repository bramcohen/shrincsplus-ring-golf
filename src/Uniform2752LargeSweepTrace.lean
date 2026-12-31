import Uniform2752LargeSweepWalk
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

variable {X : Type} [Fintype X]

abbrev Trace (X : Type) (n : ℕ) := Fin n → X × Fin 30

/-- A fixed sequence of successor counts and exit classes. -/
def traceMass (p e : ℕ) (g : X → ℚ) :
    {n : ℕ} → (Fin n → Block X) → Bool → X → Trace X n → ℚ
  | 0, _, paid, i, _ => if paid then g i else 0
  | _+1, B, paid, i, t =>
    if (t 0).2.val ≤ e then
      (B 0).mass i (t 0).1 (t 0).2 *
        traceMass p e g (fun b => B b.succ) (paid || decide (p < (t 0).2.val))
          (t 0).1 (fun b => t b.succ)
    else 0

theorem trace_sum (p e : ℕ) (g : X → ℚ) {n : ℕ} (B : Fin n → Block X)
    (paid : Bool) (i : X) :
    ∑ t : Trace X n, traceMass p e g B paid i t = walk p e g (List.ofFn B) paid i := by
  induction n generalizing paid i with
  | zero => simp [traceMass,walk]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X × Fin 30))
      (fun t => traceMass p e g B paid i t), Fintype.sum_prod_type, Fintype.sum_prod_type,
      List.ofFn_succ,walk]
    refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
    simp only [Fin.consEquiv_apply,traceMass,Fin.cons_zero,Fin.cons_succ]
    by_cases h : d.val ≤ e
    · simp only [h,if_true,← mul_sum,ih]
    · simp [h]

#print axioms trace_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
