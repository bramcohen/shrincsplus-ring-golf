import Uniform2754OrderedPrefixEmbeddings
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

variable {I : Type} [DecidableEq I] {V : Finset I} {i : I}

variable [Fintype I] {J K F : Type} [Fintype J] [Fintype K] [Fintype F] [DecidableEq F]

theorem in_picks (f : J ↪ I) (V : Finset I) : f ∈ picks J V ↔ ∀ a, f a ∈ V := by
  simp [picks,used,image_subset_iff]

def splitPicks (J K : Type) [Fintype J] [Fintype K] (V U : Finset I) :=
  univ.filter fun f : J ⊕ K ↪ I =>
    (∀ a, f (.inl a) ∈ V) ∧ (∀ b, f (.inr b) ∈ U)

def restrictTwo (f : J ⊕ K ↪ I) : (J ↪ I) × (K ↪ I) :=
  (⟨fun a => f (.inl a),fun _ _ h => Sum.inl.inj (f.injective h)⟩,
   ⟨fun b => f (.inr b),fun _ _ h => Sum.inr.inj (f.injective h)⟩)

theorem split_cost (W : I → ℚ) (J K : Type) [Fintype J] [Fintype K] (V U : Finset I)
    (dis : Disjoint V U) :
    (∑ f ∈ splitPicks J K V U, ∏ a, W (f a)) =
      coeff W V (Fintype.card J) * coeff W U (Fintype.card K) := by
  rw [←embeddings J,←embeddings K,sum_mul_sum,←sum_product (f:=fun t : (J ↪ I) × (K ↪ I) =>
    (∏ a, W (t.1 a)) * ∏ b, W (t.2 b))]
  refine sum_bij (fun f _ => restrictTwo f) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_product,in_picks,in_picks]
    exact (mem_filter.mp hf).2
  · intro f _ g _ same
    apply Function.Embedding.ext
    rintro (a|b)
    · exact congrArg (fun t : (J ↪ I) × (K ↪ I) => t.1 a) same
    exact congrArg (fun t : (J ↪ I) × (K ↪ I) => t.2 b) same
  · rintro ⟨f,g⟩ h
    obtain ⟨hf,hg⟩ := mem_product.mp h
    have a := (in_picks f V).mp hf
    have b := (in_picks g U).mp hg
    have ne (j k) : f j ≠ g k := fun e => (disjoint_left.mp dis (a j)) (e.symm ▸ b k)
    have inj : Function.Injective (Sum.elim f g) := by
      rintro (j|k) (l|r) e
      · exact congrArg Sum.inl (f.injective e)
      · exact False.elim (ne j r e)
      · exact False.elim (ne l k e.symm)
      exact congrArg Sum.inr (g.injective e)
    exact ⟨⟨_,inj⟩,mem_filter.mpr ⟨mem_univ _,a,b⟩,rfl⟩
  intro f _
  rw [Fintype.prod_sum_type]
  rfl
#print axioms split_cost
end
end Uniform2754.OrderedAssign.Prefix
