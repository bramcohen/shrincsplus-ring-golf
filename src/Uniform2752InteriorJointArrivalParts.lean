import Uniform2752InteriorJointCompulsorySplit

/-! JointCompulsorySplit2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
open Bands.Arrival.DatedOrders

variable (B D : Fin 4 → Finset (Fin q))

def marked (x : Tagged B) : Prop := x.2.val ∈ D x.1

def removedPart (sub : ∀ i, D i ⊆ B i) :
    Tagged D ≃ {x : Tagged B // marked B D x} where
  toFun x := ⟨⟨x.1,⟨x.2.val,sub _ x.2.property⟩⟩,x.2.property⟩
  invFun x := ⟨x.val.1,⟨x.val.2.val,x.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def extraPart : Tagged (fun i => B i \ D i) ≃ {x : Tagged B // ¬ marked B D x} where
  toFun x := ⟨⟨x.1,⟨x.2.val,(mem_sdiff.mp x.2.property).1⟩⟩,(mem_sdiff.mp x.2.property).2⟩
  invFun x := ⟨x.val.1,⟨x.val.2.val,mem_sdiff.mpr ⟨x.val.2.property,x.property⟩⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def arrivalParts (sub : ∀ i, D i ⊆ B i) :
    Tagged D ⊕ Tagged (fun i => B i \ D i) ≃ Tagged B :=
  (Equiv.sumCongr (removedPart B D sub) (extraPart B D)).trans (Equiv.sumCompl (marked B D))

theorem arrivalCount (sub : ∀ i, D i ⊆ B i) :
    Fintype.card (Tagged D) + Fintype.card (Tagged (fun i => B i \ D i)) =
    Fintype.card (Tagged B) := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (arrivalParts B D sub)

variable (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) (d : Recipe k q)

abbrev requiredAt (i : Fin 4) := d.removeAt (slot44 b i)
abbrev extrasAt (i : Fin 4) := arrive k a r (slot44 b i).val \ requiredAt b d i

def blockParts (sub : ∀ s : Fin 44, d.removeAt s ⊆ arrive k a r s.val) :
    ↥(centersAt k a r (4*b.val)) ⊕ (Tagged (requiredAt b d) ⊕ Tagged (extrasAt k a r b d)) ≃
      BlockNames k a r (4*b.val) :=
  Equiv.sumCongr (Equiv.refl _) (arrivalParts (fun i => arrive k a r (slot44 b i).val)
    (requiredAt b d) (fun i => sub (slot44 b i)))

theorem extraLabel (sub : ∀ s : Fin 44, d.removeAt s ⊆ arrive k a r s.val)
    (x : Tagged (extrasAt k a r b d)) :
    blockLabel k a r (4*b.val) (blockParts k a r b d sub (.inr (.inr x))) = x.2.val := rfl

theorem requiredLabel (sub : ∀ s : Fin 44, d.removeAt s ⊆ arrive k a r s.val)
    (x : Tagged (requiredAt b d)) :
    blockLabel k a r (4*b.val) (blockParts k a r b d sub (.inr (.inl x))) = x.2.val := rfl

#print axioms arrivalCount
#print axioms extraLabel
#print axioms requiredLabel
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
