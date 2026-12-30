import Uniform2752InteriorHistoryTape

/-! Turn intervals for one fixed history. Different labels use
different coordinates. Adjacent intervals of one label may touch. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {I Λ : Type} [Fintype I] [Fintype Λ] {T : ℕ}

structure Intervals (I Λ : Type) (T : ℕ) where
  label : I → Λ
  start : I → ℕ
  len : I → ℕ
  stop : ∀ i, start i + len i ≤ T
  sep : ∀ i j, i ≠ j → label i = label j →
    start i + len i ≤ start j ∨ start j + len j ≤ start i

namespace Intervals
variable (D : Intervals I Λ T)

def slot (a : Σ i, Fin (D.len i)) : Λ × Fin T :=
  (D.label a.1,⟨D.start a.1 + a.2.val, (Nat.add_lt_add_left a.2.isLt _).trans_le (D.stop _)⟩)

theorem injective : Function.Injective D.slot := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have same : D.label i = D.label j := congrArg Prod.fst eq
  have date : D.start i + x.val = D.start j + y.val :=
    congrArg (fun a : Λ × Fin T => a.2.val) eq
  have ij : i = j := by
    by_contra ne
    rcases D.sep i j ne same with h|h <;> omega
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel date))

theorem factors (w : ∀ i, Bits (D.len i) → ℚ) :
    avg (fun b : Λ → Bits T => ∏ i, w i (fun j =>
      b (D.label i) ⟨D.start i + j.val,(Nat.add_lt_add_left j.isLt _).trans_le (D.stop i)⟩)) =
      ∏ i, avg (w i) := by
  let e : (Λ → Bits T) ≃ (Λ × Fin T → Bool) :=
    ⟨Function.uncurry, Function.curry, fun _ => rfl, fun _ => rfl⟩
  exact (avg_transport e (fun b => ∏ i, w i (fun j => b (D.slot ⟨i,j⟩)))).trans
    (avg_intervals D.len D.slot D.injective w)

#print axioms injective
#print axioms factors
end Intervals
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
