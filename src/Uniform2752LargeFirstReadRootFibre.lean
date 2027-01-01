import Uniform2752LargeFirstReadRootChoices

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {X Y I M : Type} [DecidableEq I] [Fintype I] [DecidableEq X]

def menuCoefficient (D : Finset Y) (site : Y → Finset X) (w : Y → ℚ) (U : Finset X) :=
  ∑ a ∈ D with site a = U, w a

theorem menu_nn (D : Finset Y) (site : Y → Finset X) (w : Y → ℚ)
    (nn : ∀ a ∈ D, 0 ≤ w a) (U : Finset X) : 0 ≤ menuCoefficient D site w U :=
  sum_nonneg fun a ha => nn a (mem_filter.mp ha).1

theorem ordinary_fibre (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (p : I → Finset X) :
    (∑ a ∈ Fintype.piFinset D with ∀ i, site i (a i) = p i, ∏ i, w i (a i)) =
      ∏ i, menuCoefficient (D i) (site i) (w i) (p i) := by
  have eq : (Fintype.piFinset D).filter (fun a => ∀ i, site i (a i) = p i) =
      Fintype.piFinset (fun i => (D i).filter fun a => site i a = p i) := by
    ext a
    simp only [mem_filter,Fintype.mem_piFinset,forall_and]
  rw [eq,← prod_univ_sum]
  rfl

def unionChoice (first : Y → Finset X) (site : I → M → Finset X)
    (z : Y × (I → M)) : Unit ⊕ I → Finset X :=
  Sum.elim (fun _ => first z.1) (fun i => site i (z.2 i))

theorem combined_fibre (B : Finset Y) (first : Y → Finset X) (fee : Y → ℚ)
    (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (p : Unit ⊕ I → Finset X) :
    (∑ z ∈ B ×ˢ Fintype.piFinset D with ∀ i, unionChoice first site z i = p i,
      fee z.1 * ∏ i, w i (z.2 i)) =
    menuCoefficient B first fee (p (.inl ())) *
      ∏ i, menuCoefficient (D i) (site i) (w i) (p (.inr i)) := by
  have eq : (B ×ˢ Fintype.piFinset D).filter (fun z => ∀ i, unionChoice first site z i = p i) =
      (B.filter fun y => first y = p (.inl ())) ×ˢ
        ((Fintype.piFinset D).filter fun a => ∀ i, site i (a i) = p (.inr i)) := by
    ext z
    simp only [mem_filter,mem_product,Sum.forall,unionChoice,Sum.elim_inl,Sum.elim_inr]
    rw [and_and_and_comm]
    exact and_congr (and_congr_right fun _ => ⟨fun h => h (),fun h u => by cases u; exact h⟩) Iff.rfl
  rw [eq,sum_product,← ordinary_fibre D site w (fun i => p (.inr i)),menuCoefficient,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]

#print axioms combined_fibre
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
