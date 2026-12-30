import Uniform2752InteriorFoldLaw
import Alias29ContactsBits
import Mathlib

/-! Independent turn intervals. Restrict a uniform tape along an
injection, discard its unused bits, and split the selected bits
into a dependent family of words. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_transport (e : X ≃ Y) (g : Y → ℚ) :
    avg (fun x => g (e x)) = avg g := by
  simpa only [Equiv.apply_symm_apply] using avg_equiv e (fun x => g (e x))

theorem avg_restrict {V : Type} [Fintype V] [Nonempty V]
    (f : X → Y) (inj : Function.Injective f) (g : (X → V) → ℚ) :
    avg (fun b : Y → V => g (fun x => b (f x))) = avg g := by
  let P := fun y => y ∈ Set.range f
  let U := { y // ¬P y }
  let e : X ⊕ U ≃ Y :=
    (Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl U)).trans (Equiv.sumCompl P)
  let splitTape : (Y → V) ≃ (X → V) × (U → V) :=
    (e.symm.arrowCongr (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  exact (avg_transport splitTape (fun z => g z.1)).trans (avg_fst g)

variable {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]

theorem avg_factors (w : ∀ i, B i → ℚ) :
    avg (fun x : ∀ i, B i => ∏ i, w i (x i)) = ∏ i, avg (w i) := by
  unfold avg
  rw [← Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod,prod_div_distrib]

def wordsEquiv (n : I → ℕ) : ((Σ i, Fin (n i)) → Bool) ≃ (∀ i, Bits (n i)) where
  toFun b i j := b ⟨i,j⟩
  invFun w x := w x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_intervals (n : I → ℕ) (site : (Σ i, Fin (n i)) → Y)
    (inj : Function.Injective site) (w : ∀ i, Bits (n i) → ℚ) :
    avg (fun b : Y → Bool => ∏ i, w i (fun j => b (site ⟨i,j⟩))) = ∏ i, avg (w i) := by
  let g := fun x : ∀ i, Bits (n i) => ∏ i, w i (x i)
  exact (avg_restrict site inj (fun b => g (wordsEquiv n b))).trans
    ((avg_transport (wordsEquiv n) g).trans (avg_factors w))

theorem avg_prescribed {n : ℕ} (b : Bits n) :
    avg (fun w => if w = b then (1 : ℚ) else 0) = 1 / 2^n := by
  simp [avg,bitCount]

theorem avg_endpoint (x n y : ℕ) :
    avg (fun w => if endpoint x n w = y then (1 : ℚ) else 0) =
      ((fiber x n y).card : ℚ) / 2^n := by
  rw [avg,bitCount,← sum_filter]
  simp [fiber]

#print axioms avg_transport
#print axioms avg_restrict
#print axioms avg_factors
#print axioms avg_intervals
#print axioms avg_prescribed
#print axioms avg_endpoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
