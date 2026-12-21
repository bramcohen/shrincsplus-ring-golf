import Uniform2754OrderedPrefixSplit
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

variable {I : Type} [DecidableEq I] {V : Finset I} {i : I}

variable [Fintype I] {J K F : Type} [Fintype J] [Fintype K] [Fintype F] [DecidableEq F]

def eligible (J F : Type) [Fintype J] [Fintype F] (V U : Finset I) :=
  splitPicks J F V (V ∪ U)

def extra (V : Finset I) (f : J ⊕ F ↪ I) := univ.filter fun a => f (.inr a) ∈ V

def reorder (J : Type) (P : Finset F) :
    ((J ⊕ ↥P) ⊕ {x // x ∉ P}) ≃ J ⊕ F :=
  (Equiv.sumAssoc ..).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCompl (fun x => x ∈ P)))

theorem rearranged (J : Type) [Fintype J] (P : Finset F) (V U : Finset I)
    (dis : Disjoint V U) (f : J ⊕ F ↪ I) :
    f ∈ (eligible J F V U).filter (fun f => extra V f=P) ↔
      (reorder J P).toEmbedding.trans f ∈ splitPicks (J ⊕ ↥P) {x // x ∉ P} V U := by
  simp only [eligible,splitPicks,mem_filter,mem_univ,true_and]
  change (((∀ a, f (.inl a) ∈ V) ∧ (∀ b, f (.inr b) ∈ V ∪ U)) ∧ extra V f = P) ↔
    (∀ a : J ⊕ ↥P, f (reorder J P (.inl a)) ∈ V) ∧
      (∀ b : {x // x ∉ P}, f (.inr b.val) ∈ U)
  have h (b : F) : b ∈ extra V f ↔ f (.inr b) ∈ V := by simp [extra]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    rw [e] at h
    constructor
    · rintro (x|y)
      · exact a x
      exact (h y.val).mp y.property
    intro y
    exact (mem_union.mp (b y.val)).resolve_left (mt (h y.val).mpr y.property)
  rintro ⟨a,b⟩
  have yes (x) (hx : x ∈ P) : f (.inr x) ∈ V := a (.inr ⟨x,hx⟩)
  refine ⟨⟨fun x => a (.inl x),fun x => mem_union.mpr ?_⟩,?_⟩
  · by_cases hx : x ∈ P
    · exact .inl (yes x hx)
    exact .inr (b ⟨x,hx⟩)
  ext x
  rw [h]
  exact ⟨fun m => Classical.byContradiction fun ne => disjoint_left.mp dis m (b ⟨x,ne⟩),yes x⟩

#print axioms rearranged
end
end Uniform2754.OrderedAssign.Prefix
