import Uniform2752LargeFirstReadRootFibre

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y I M : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
    (B : Finset Y) (first : Y → Finset X) (fee : Y → ℚ)
    (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (v : Root X) (u : I → Root X)
    (one : ∀ U, v.coeff U = menuCoefficient B first fee U)
    (many : ∀ i U, (u i).coeff U = menuCoefficient (D i) (site i) (w i) U)

def rootAt (v : Root X) (u : I → Root X) : Unit ⊕ I → Root X :=
  Sum.elim (fun _ => v) u

include one many in
theorem integrate_product (E : X → X → Prop) (is : List (Unit ⊕ I))
    (nd : is.Nodup) (all : is.toFinset = univ)
    (ok : ∀ y ∈ B, ∀ a ∈ Fintype.piFinset D, compatible E (unionChoice first site (y,a)) is)
    (F : Finset X → ℚ) (nn : ∀ A, 0 ≤ F A) :
    (∑ y ∈ B, ∑ a ∈ Fintype.piFinset D, (fee y * ∏ i, w i (a i)) *
      F (univ.biUnion (unionChoice first site (y,a)))) ≤
      integrate E (is.map (rootAt v u)) F := by
  let g := fun z : Y × (I → M) => fee z.1 * ∏ i, w i (z.2 i)
  have bound := integrate_choices E (rootAt v u) (unionChoice first site) g is
    (B ×ˢ Fintype.piFinset D) 1 F nd nn
  rw [all,sum_product,one_mul] at bound
  apply bound
  · intro z hz
    exact ok _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  intro p
  have iff (q : Unit ⊕ I → Prop) : (∀ i ∈ is, q i) ↔ ∀ i, q i :=
    ⟨fun h i => h i (List.mem_toFinset.mp (all.symm ▸ mem_univ i)), fun h i _ => h i⟩
  simp only [iff,g,one_mul]
  rw [combined_fibre,Fintype.prod_sum_type]
  simp [rootAt,one,many]

#print axioms integrate_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
