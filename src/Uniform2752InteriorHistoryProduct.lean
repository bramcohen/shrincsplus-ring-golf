import Uniform2752InteriorHistoryTurn

/-! The positive-prescription comparison for one fixed assignment.
Keep the complete target and guard-column data together until the
last expectation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {k : Fin 3} {q : ℕ} {T : Fin 11 → Type} [∀ i, Fintype (T i)]
    {I : Type} [Fintype I]

theorem positive_product (label : Outside k q → ∀ i, T i → Fin q)
    (inj : ∀ o i, Function.Injective (label o i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (nn : ∀ i t v, 0 ≤ test i t v)
    (g : Bucket q → Ticket → ℚ) (rest : Outside k q → ℚ)
    (vectors : ∀ o a r, Function.uncurry g ((splitAll k q).symm (o,a,r)) ≤
      (∏ i, test i (r i) (fun x => a (label o i x) i)) * rest o)
    (used : Fin q → Bool) (D : Intervals I (Fin q) 45)
    (w : ∀ i, Bits (D.len i) → ℚ) (C : GuardData k q → ℚ)
    (turns : ∀ o d, let z := augmented k used (o,d);
      rest o ≤ (∏ i, w i (fun j => z.1 (D.label i)
        ⟨D.start i + j.val,(Nat.add_lt_add_left j.isLt _).trans_le (D.stop i)⟩)) * C z.2) :
    avg (fun a => avg (g a)) ≤ ((∏ i, avg (w i)) * avg C) *
      ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  refine (vector_bound label inj test g rest vectors).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [← D.factors w]
    exact tape_bound used rest _ C turns
  · refine prod_nonneg fun i _ => ?_
    unfold avg
    exact div_nonneg (sum_nonneg fun v _ => div_nonneg
      (sum_nonneg fun t _ => nn i t v) (by positivity)) (by positivity)

#print axioms positive_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
