import Uniform2754OrderedPrefixTariff
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {I J F : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype F]

def remainingPicks (W : I → ℚ) (f : J ↪ I) (d : ℕ) :=
  coeff W (used f)ᶜ d

def distinct (f : J ↪ I) (g : F ↪ I) := ∀ j b, f j ≠ g b

theorem appendCost (W : I → ℚ) (M : (J ↪ I) → ℚ) (F : Type) [Fintype F] :
    (∑ f, M f * remainingPicks W f (Fintype.card F)) =
      ∑ u : J ⊕ F ↪ I, M (restrictTwo u).1 * ∏ b, W (u (.inr b)) := by
  let V := univ.filter fun a : (J ↪ I) × (F ↪ I) => distinct a.1 a.2
  let P := fun a : (J ↪ I) × (F ↪ I) => M a.1 * ∏ b, W (a.2 b)
  have eq : (∑ f, M f * remainingPicks W f (Fintype.card F)) = ∑ a ∈ V, P a := by
    unfold V
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    rw [remainingPicks,←embeddings F,mul_sum]
    have m : picks F (used f)ᶜ = univ.filter (distinct f) := by
      ext g
      simp only [in_picks,mem_compl,used,mem_image,mem_univ,true_and,mem_filter,distinct]
      constructor
      · intro h j b e
        exact h b ⟨j,e⟩
      rintro h b ⟨j,e⟩
      exact h j b e
    rw [m,sum_filter]
  rw [eq]
  symm
  refine sum_bij (fun u _ => restrictTwo u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _,fun j b e => Sum.inl_ne_inr (u.injective e)⟩
  · intro u _ v _ h
    apply Function.Embedding.ext
    rintro (j|b)
    · exact congrArg (fun z : (J ↪ I) × (F ↪ I) => z.1 j) h
    exact congrArg (fun z : (J ↪ I) × (F ↪ I) => z.2 b) h
  rintro ⟨f,g⟩ h
  have ne : distinct f g := (mem_filter.mp h).2
  have inj : Function.Injective (Sum.elim f g) := by
    rintro (j|b) (k|c) e
    · exact congrArg Sum.inl (f.injective e)
    · exact False.elim (ne j c e)
    · exact False.elim (ne k b e.symm)
    exact congrArg Sum.inr (g.injective e)
  exact ⟨⟨_,inj⟩,mem_univ _,rfl⟩
#print axioms appendCost
end
end Uniform2754.OrderedAssign.Prefix
