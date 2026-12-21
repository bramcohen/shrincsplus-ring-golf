import Uniform2754OrderedPrefixPoly
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

variable {I : Type} [DecidableEq I] {V : Finset I} {i : I}

variable {J : Type} [Fintype J]

def used (f : J ↪ I) := univ.image f

theorem used_card (f : J ↪ I) : (used f).card = Fintype.card J := by
  rw [used,card_image_of_injective _ f.injective,card_univ]

theorem used_mem (f : J ↪ I) (a : J) : f a ∈ used f :=
  mem_image.mpr ⟨a,mem_univ _,rfl⟩

variable [Fintype I]

def picks (J : Type) [Fintype J] (V : Finset I) :=
  univ.filter fun f : J ↪ I => used f ⊆ V

theorem fiber (V T : Finset I) (h : T ∈ V.powersetCard (Fintype.card J)) :
    ((picks J V).filter fun f => used f = T).card = (Fintype.card J).factorial := by
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp h
  let lift := fun f : J ↪ ↥T => f.trans (Function.Embedding.subtype (· ∈ T))
  have e (f : J ↪ ↥T) : used (lift f) = T := by
    refine eq_of_subset_of_card_le ?_ (by rw [eq,used_card])
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact (f b).property
  have inj : Function.Injective lift := by
    intro f g hfg
    ext x
    exact congrArg (fun u : J ↪ I => u x) hfg
  have sur : Set.SurjOn lift (↑(univ : Finset (J ↪ ↥T)))
      (↑((picks J V).filter fun f => used f=T)) := by
    intro f hf
    have r := (mem_filter.mp hf).2
    let F : J ↪ ↥T := ⟨fun a => ⟨f a,by rw [←r];exact used_mem f a⟩,
      fun _ _ u => f.injective (congrArg Subtype.val u)⟩
    exact ⟨F,mem_univ _,rfl⟩
  have c := card_bij (s:=(univ : Finset (J ↪ ↥T)))
    (t:=((picks J V).filter fun f => used f=T)) (fun f _ => lift f)
    (fun f _ => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e];exact sub⟩,e f⟩)
    (fun _ _ _ _ r => inj r) (fun f hf => by obtain ⟨g,u,r⟩ := sur hf;exact ⟨g,u,r⟩)
  rw [←c,card_univ,Fintype.card_embedding_eq,Fintype.card_coe,eq,Nat.descFactorial_self]

theorem embeddings (J : Type) [Fintype J] (W : I → ℚ) (V : Finset I) :
    (∑ f ∈ picks J V, ∏ j, W (f j)) = coeff W V (Fintype.card J) := by
  have maps : ∀ f ∈ picks J V, used f ∈ V.powersetCard (Fintype.card J) :=
    fun f hf => mem_powersetCard.mpr ⟨(mem_filter.mp hf).2,used_card f⟩
  rw [←sum_fiberwise_of_maps_to maps,coeff,mul_sum]
  apply sum_congr rfl
  intro T hT
  have c := fiber (J:=J) V T hT
  rw [←c,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro f hf
  rw [←(mem_filter.mp hf).2,used,prod_image f.injective.injOn]
#print axioms embeddings
end
end Uniform2754.OrderedAssign.Prefix
