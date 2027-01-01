import Uniform2752LargeSweepTrace

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

variable {X : Type} {n : ℕ}

def accepts (p e : ℕ) (paid : Bool) (t : Trace X n) : Prop :=
  (∀ b, (t b).2.val ≤ e) ∧ (paid = true ∨ ∃ b, p < (t b).2.val)

theorem accepts_cons (p e : ℕ) (paid : Bool) (t : Trace X (n+1)) :
    accepts p e paid t ↔ (t 0).2.val ≤ e ∧
      accepts p e (paid || decide (p < (t 0).2.val)) (fun b : Fin n => t b.succ) := by
  simp only [accepts,Fin.forall_fin_succ,Fin.exists_fin_succ,Bool.or_eq_true,
    decide_eq_true_eq,and_assoc,or_assoc]

/-- With an accepted trace all factors are unrestricted block masses. -/
def productMass (g : X → ℚ) :
    {m : ℕ} → (Fin m → Block X) → X → Trace X m → ℚ
  | 0, _, i, _ => g i
  | _+1, B, i, t => (B 0).mass i (t 0).1 (t 0).2 *
      productMass g (fun b => B b.succ) (t 0).1 (fun b => t b.succ)

open scoped Classical in
theorem trace_gate (p e : ℕ) (g : X → ℚ) (B : Fin n → Block X) (paid : Bool)
    (i : X) (t : Trace X n) :
    traceMass p e g B paid i t = if accepts p e paid t then productMass g B i t else 0 := by
  induction n generalizing paid i with
  | zero => simp [accepts,traceMass,productMass]
  | succ n ih =>
    rw [traceMass,productMass,accepts_cons,ih]
    split_ifs <;> simp_all

#print axioms trace_gate
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
