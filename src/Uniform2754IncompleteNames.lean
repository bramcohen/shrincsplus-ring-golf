import Uniform2754IncompleteRowsSound

namespace Uniform2754.IncompleteRows
open Finset
noncomputable section
open scoped Classical

namespace Names
variable {q h : ℕ} (J : Finset (Fin h)) (U : Finset (Fin q))

/-- The slot indices describe first uses. A reuse has no new index. -/
abbrev Assignments := {f : Fin h ↪ Fin q // ∀ i, f i ∈ U ↔ i ∈ J}
abbrev Parts := (↥J ↪ ↥U) × (↥(Jᶜ) ↪ ↥(Uᶜ))

def restrictNames (f : Assignments J U) : Parts J U :=
  (⟨fun i => ⟨f.val i, (f.property i).mpr i.property⟩,
    fun _ _ e => Subtype.ext (f.val.injective (congrArg Subtype.val e))⟩,
   ⟨fun i => ⟨f.val i, mem_compl.mpr (mt (f.property i).mp (mem_compl.mp i.property))⟩,
    fun _ _ e => Subtype.ext (f.val.injective (congrArg Subtype.val e))⟩)

def joinNames (p : Parts J U) (i : Fin h) : Fin q :=
  if m : i ∈ J then p.1 ⟨i,m⟩ else p.2 ⟨i,mem_compl.mpr m⟩

theorem joinMem (p : Parts J U) (i : Fin h) : joinNames J U p i ∈ U ↔ i ∈ J := by
  unfold joinNames
  split
  · exact iff_of_true (p.1 _).property ‹_›
  exact iff_of_false (mem_compl.mp (p.2 _).property) ‹_›

def assemble (p : Parts J U) : Assignments J U := by
  refine ⟨⟨joinNames J U p,?_⟩,joinMem J U p⟩
  intro i j eq
  have same : i ∈ J ↔ j ∈ J := by rw [← joinMem J U p i,eq,joinMem]
  by_cases m : i ∈ J
  · rw [joinNames,joinNames,dif_pos m,dif_pos (same.mp m)] at eq
    exact congrArg Subtype.val (p.1.injective (Subtype.ext eq))
  rw [joinNames,joinNames,dif_neg m,dif_neg (mt same.mpr m)] at eq
  exact congrArg Subtype.val (p.2.injective (Subtype.ext eq))

def splitNames : Assignments J U ≃ Parts J U where
  toFun := restrictNames J U
  invFun := assemble J U
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext; intro i
    change joinNames J U (restrictNames J U f) i = f.val i
    unfold joinNames; split <;> rfl
  right_inv p := by
    apply Prod.ext
    · apply Function.Embedding.ext; intro i; apply Subtype.ext
      change joinNames J U p i = (p.1 i).val
      rw [joinNames,dif_pos i.property]
    · apply Function.Embedding.ext; intro i; apply Subtype.ext
      change joinNames J U p i = (p.2 i).val
      rw [joinNames,dif_neg (mem_compl.mp i.property)]

theorem count (eq : J.card = U.card) :
    Fintype.card (Assignments J U) = U.card.factorial * (q-U.card).descFactorial (h-U.card) := by
  rw [Fintype.card_congr (splitNames J U),Fintype.card_prod,
    Fintype.card_embedding_eq,Fintype.card_embedding_eq]
  simp only [Fintype.card_coe,card_compl,Fintype.card_fin,eq,Nat.descFactorial_self]

theorem price (eq : J.card = U.card) (hi : h ≤ q) :
    (∑ _ : Assignments J U, (1:ℚ≥0) / 2048^h) = names q h U.card := by
  have small : U.card ≤ h := by simpa [eq] using card_le_univ J
  rw [sum_const,card_univ,count J U eq,nsmul_eq_mul,names,if_pos ⟨small,hi⟩,
    pow_mul,show (2:ℚ≥0)^11=2048 by norm_num,Nat.cast_mul,mul_one_div]

#print axioms price
end Names
end
end Uniform2754.IncompleteRows
