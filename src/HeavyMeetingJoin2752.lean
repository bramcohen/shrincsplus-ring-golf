import HeavyMeetingLegal2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {H L R : Type} [Fintype L] [Fintype R] {A B C : Finset H}

def joinLists (u : L ≃ ↥A) (v : R ≃ ↥B) (eq : C = A ∪ B) (dis : Disjoint A B) :
    (L ⊕ R) ≃ ↥C :=
  let g : L ⊕ R → ↥C := Sum.elim
    (fun l => ⟨(u l).val,by rw [eq]; exact mem_union_left _ (u l).property⟩)
    (fun r => ⟨(v r).val,by rw [eq]; exact mem_union_right _ (v r).property⟩)
  Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨by
    rintro (l|r) (x|y) h
    · exact congrArg Sum.inl (u.injective (Subtype.ext (congrArg Subtype.val h)))
    · have e : (u l).val = (v y).val := congrArg Subtype.val h
      exact False.elim (disjoint_left.mp dis (u l).property (e.symm ▸ (v y).property))
    · have e : (v r).val = (u x).val := congrArg Subtype.val h
      exact False.elim (disjoint_left.mp dis (u x).property (e ▸ (v r).property))
    exact congrArg Sum.inr (v.injective (Subtype.ext (congrArg Subtype.val h))),by
      rw [Fintype.card_sum,Fintype.card_congr u,Fintype.card_congr v,
        Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,eq,card_union_of_disjoint dis]⟩)

theorem join_left (u : L ≃ ↥A) (v : R ≃ ↥B) (eq : C = A ∪ B) (dis : Disjoint A B) (l : L) :
    (joinLists u v eq dis (.inl l)).val = (u l).val := rfl

theorem join_right (u : L ≃ ↥A) (v : R ≃ ↥B) (eq : C = A ∪ B) (dis : Disjoint A B) (r : R) :
    (joinLists u v eq dis (.inr r)).val = (v r).val := rfl

#print axioms join_left
#print axioms join_right
end Meeting
end
end Uniform2752.Heavy.Middle
