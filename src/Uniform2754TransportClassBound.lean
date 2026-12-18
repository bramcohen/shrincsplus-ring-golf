import Uniform2754TransportPartitionSum
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base)
    (d : Driver K A) (z : A) (n : ℕ) (choose : A → K → Half × Half)
    (again : List K) (fs : List (Visit w)) (s : Finset Table) (accept : Cursor K A → Prop)

def successful : Finset Table := s.filter fun T => ∃ out, accept out ∧ w.Complete b T d z n out choose

def isClass (c : Finset Table) : Prop :=
  ∃ T ∈ s, ∃ out, accept out ∧ ∃ g : w.Complete b T d z n out choose,
    c = w.historyEvent b T d g again fs ∩ s

set_option linter.constructorNameAsVariable false in
theorem class_cover (U : Table) :
    U ∈ w.successful b d z n choose s accept ↔
      ∃ c, w.isClass b d z n choose again fs s accept c ∧ U ∈ c := by
  rw [successful,mem_filter]
  constructor
  · rintro ⟨us,out,ha,g⟩
    refine ⟨_,⟨U,us,out,ha,g,rfl⟩,?_⟩
    rw [mem_inter]
    exact ⟨w.self_member b U d g again fs,us⟩
  · rintro ⟨_,⟨T,_,out,ha,g,rfl⟩,hu⟩
    rw [mem_inter] at hu
    obtain ⟨h,_⟩ := w.member_center b T U d g again fs hu.1
    exact ⟨hu.2,out,ha,h⟩

set_option linter.constructorNameAsVariable false in
theorem class_bound (f : Table → ℚ) (cap : ℚ)
    (localBound : ∀ T ∈ s, ∀ out, accept out → ∀ g : w.Complete b T d z n out choose,
      let c := w.historyEvent b T d g again fs ∩ s
      (∑ i ∈ c, f i) ≤ cap * c.card) :
    (∑ i ∈ w.successful b d z n choose s accept, f i) ≤
      cap * (w.successful b d z n choose s accept).card := by
  apply sum_classes _ _ (w.class_cover b d z n choose again fs s accept)
  · rintro _ ⟨T,_,out,_,g,rfl⟩ _ ⟨V,_,other,_,h,rfl⟩ U u v
    rw [mem_inter] at u v
    rw [(w.event_identical b T U d g again fs h u.1 v.1).2.1]
  · rintro _ ⟨T,ht,out,ha,g,rfl⟩
    exact localBound T ht out ha g

#print axioms class_bound
end
end Uniform2754.Menu.Transport.QueueSite.Layout
