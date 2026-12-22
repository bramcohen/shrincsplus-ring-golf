import Uniform2754OrderedStartBulk

namespace Uniform2754.OrderedStart.Pivot
open Finset
open _root_.Short2755.Primary.RootGame.Alias29
open Reentry Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {X I : Type} (p : X → Contacts.Path) (S : Finset X) (M : ℚ)
    (f : I → X → Contacts.Path) (U : I → Finset X) (N : I → ℚ) (b : ℕ)

/-- Target tickets paired with one ticket per active owner, subject to
a specified vector of offsets at the census date. -/
def fiber (R : Finset I) (δ : I → Site) :=
  (S ×ˢ Fintype.piFinset (fun i : R => U i)).filter fun a =>
    ∀ i : R, (f i (a.2 i)).site b = (p a.1).site b + δ i

theorem fiberMass (R : Finset I) (δ : I → Site) :
    ((fiber p S f U b R δ).card : ℚ) / (M * ∏ i ∈ R, N i) =
      ∑ z, weight p S M b z * ∏ i ∈ R, weight (f i) (U i) (N i) b (z + δ i) := by
  rw [card_eq_sum_card_fiberwise (f:=fun a => (p a.1).site b)
    (t:=univ) (fun _ _ => mem_univ _),Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro z _
  let T := S.filter fun x => (p x).site b = z
  let V := fun i : I => (U i).filter fun x => (f i x).site b = z + δ i
  have eq : ((fiber p S f U b R δ).filter fun a => (p a.1).site b = z) =
      T ×ˢ Fintype.piFinset (fun i : R => V i) := by
    ext a
    simp only [fiber,mem_filter,mem_product,Fintype.mem_piFinset,T,V]
    constructor
    · rintro ⟨⟨⟨x,y⟩,d⟩,e⟩
      exact ⟨⟨x,e⟩,fun i => ⟨y i,(d i).trans (by rw [e])⟩⟩
    rintro ⟨⟨x,e⟩,v⟩
    exact ⟨⟨⟨x,fun i => (v i).1⟩,fun i => (v i).2.trans (by rw [e])⟩,e⟩
  rw [eq,card_product,Fintype.card_piFinset,Nat.cast_mul,Nat.cast_prod,
    Finset.prod_coe_sort R (fun i => ((V i).card : ℚ))]
  unfold weight
  rw [prod_div_distrib,div_mul_div_comm]

#print axioms fiberMass
end
end Uniform2754.OrderedStart.Pivot
