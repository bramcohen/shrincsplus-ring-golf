import Uniform2754TransportPrice
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
set_option linter.constructorNameAsVariable false in
theorem around_eq {T U V : Table} (h : U ∈ surroundings T) (k : U ∈ surroundings V) :
    surroundings T = surroundings V := by
  rw [surroundings_mem] at h k
  ext R
  rw [surroundings_mem,surroundings_mem]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [← h i hi,← k i hi]

set_option linter.constructorNameAsVariable false in
theorem exterior_bound (P : Table → Prop) [DecidablePred P] (f : Table → ℚ) (cap : ℚ)
    (each : ∀ T, (∑ i ∈ (surroundings T).filter P, f i) ≤ cap * ((surroundings T).filter P).card) :
    (∑ i ∈ univ.filter P, f i) ≤ cap * (univ.filter P).card := by
  apply sum_classes _ (fun c => ∃ T, c = (surroundings T).filter P)
  · intro i
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro hi
      refine ⟨_,⟨i,rfl⟩,?_⟩
      rw [mem_filter,surroundings_mem]
      exact ⟨fun _ _ => rfl,hi⟩
    · rintro ⟨_,⟨T,rfl⟩,hi⟩
      rw [mem_filter] at hi
      exact hi.2
  · rintro _ ⟨T,rfl⟩ _ ⟨V,rfl⟩ U h k
    rw [mem_filter] at h k
    have eq : surroundings T = surroundings V := by
      apply around_eq (U:=U)
      · rw [surroundings_mem] at h ⊢; exact h.1
      · rw [surroundings_mem] at k ⊢; exact k.1
    rw [eq]
  · rintro _ ⟨T,rfl⟩
    exact each T

#print axioms exterior_bound
end
end Uniform2754.Menu.Transport.QueueSite.Layout
