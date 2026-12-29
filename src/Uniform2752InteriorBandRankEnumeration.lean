import Uniform2752InteriorBandMatching

/-! Enumerate the present sites by increasing rank. Earlier
records then belong to exactly the available prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type}

theorem increasing (S : Finset ι) (rank : ι → ℕ) (unique : Set.InjOn rank S) :
    ∃ e : Fin S.card ≃ ↥S, StrictMono fun i => rank (e i).val := by
  let T := S.image rank
  let f : ↥S → ↥T := fun x => ⟨rank x.val,mem_image_of_mem _ x.property⟩
  have bi : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (unique x.property y.property (congrArg Subtype.val h))
    intro y
    obtain ⟨x,hx,eq⟩ := mem_image.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let g := Equiv.ofBijective f bi
  let order := T.orderIsoOfFin (card_image_of_injOn unique)
  refine ⟨order.toEquiv.trans g.symm,?_⟩
  have eq (i : Fin S.card) : rank (g.symm (order i)).val = (order i).val :=
    congrArg Subtype.val (g.apply_symm_apply (order i))
  intro i j lt
  change rank (g.symm (order i)).val < rank (g.symm (order j)).val
  rw [eq,eq]
  exact order.strictMono lt

def enumerate (S : Finset ι) (rank : ι → ℕ) (unique : Set.InjOn rank S) :=
  (increasing S rank unique).choose

theorem earlier (S : Finset ι) (rank : ι → ℕ) (unique : Set.InjOn rank S)
    {i j : Fin S.card} :
    rank (enumerate S rank unique i).val < rank (enumerate S rank unique j).val ↔ i < j :=
  (increasing S rank unique).choose_spec.lt_iff_lt

#print axioms earlier
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels
