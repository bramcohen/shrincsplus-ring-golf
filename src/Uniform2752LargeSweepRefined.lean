import Uniform2752LargeSweepGate

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

/-- A block refined by one additional finite coordinate. -/
structure Refined (X Y : Type) [Fintype Y] where
  block : Block X
  part : X → X → Fin 30 → Y → ℚ
  total : ∀ i j d, ∑ y, part i j d y = block.mass i j d

variable {X Y : Type} [Fintype Y]

def fixedMass (g : X → ℚ) :
    {n : ℕ} → (Fin n → Refined X Y) → X → Trace X n → (Fin n → Y) → ℚ
  | 0, _, i, _, _ => g i
  | _+1, B, i, t, y => (B 0).part i (t 0).1 (t 0).2 (y 0) *
      fixedMass g (fun b => B b.succ) (t 0).1 (fun b => t b.succ) (fun b => y b.succ)

theorem sum_fixed (g : X → ℚ) {n : ℕ} (B : Fin n → Refined X Y)
    (i : X) (t : Trace X n) :
    ∑ y : Fin n → Y, fixedMass g B i t y = productMass g (fun b => (B b).block) i t := by
  induction n generalizing i with
  | zero => simp [fixedMass,productMass]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Y))
      (fun y => fixedMass g B i t y), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,fixedMass,Fin.cons_zero,Fin.cons_succ,← mul_sum,
      ih,← sum_mul,Refined.total,productMass]

#print axioms sum_fixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
