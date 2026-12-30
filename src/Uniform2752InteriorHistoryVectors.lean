import Uniform2752InteriorHistoryTape

/-! The target digit is shared by all tests within a block. Different
blocks use different coordinates even if a helper label recurs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Digit (i : Fin 11) := Fin (Paths.radix i.val)

def byBlock (q : ℕ) : (Fin q → Vector11) ≃ (∀ i, Fin q → Digit i) where
  toFun a i l := a l i
  invFun a l i := a i l
  left_inv _ := rfl
  right_inv _ := rfl

variable {q : ℕ} {T : Fin 11 → Type} [∀ i, Fintype (T i)]

theorem vector_law (label : ∀ i, T i → Fin q) (inj : ∀ i, Function.Injective (label i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ) :
    avg (fun a : Fin q → Vector11 => avg (fun r : Vector11 =>
      ∏ i, test i (r i) (fun x => a (label i x) i))) =
    ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  let g := fun (i : Fin 11) (v : T i → Digit i) => avg (fun t => test i t v)
  let f := fun (i : Fin 11) (u : Fin q → Digit i) => g i (fun x => u (label i x))
  have per (a : Fin q → Vector11) : avg (fun r : Vector11 =>
      ∏ i, test i (r i) (fun x => a (label i x) i)) = ∏ i, f i (byBlock q a i) :=
    avg_factors (B := Digit) (fun i t => test i t (fun x => a (label i x) i))
  simp_rw [per]
  refine (avg_transport (byBlock q) (fun z => ∏ i, f i (z i))).trans ((avg_factors f).trans ?_)
  refine prod_congr rfl fun i _ => ?_
  haveI : Nonempty (Digit i) := ⟨⟨0,(Paths.limits i.val).1⟩⟩
  exact avg_restrict (label i) (inj i) (g i)

#print axioms vector_law
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
