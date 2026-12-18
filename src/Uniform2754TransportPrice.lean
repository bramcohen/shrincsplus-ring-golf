import Uniform2754TransportWeightedClass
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

def Priced (f : Table → ℚ) (cap : ℚ) : Prop :=
  ∀ T ∈ s, ∀ out, accept out → ∀ g : w.Complete b T d z n out choose,
    let E := (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded
    ∃ fee : (K × Coord → Label) → ℚ,
      (∀ x ∈ box E, ∀ U ∈ w.historyPart b T d g again fs x ∩ s, f U ≤ fee x) ∧
      (∑ x ∈ box E, (∏ j, mass (x j) / norm (E j)) * fee x) ≤ cap

set_option linter.constructorNameAsVariable false in
theorem price_bound (outside : MeasurableOn (fun k => ¬LocalKey k) s)
    (f : Table → ℚ) (cap : ℚ)
    (price : w.Priced b d z n choose again fs s accept f cap) :
    (∑ i ∈ w.successful b d z n choose s accept, f i) ≤
      cap * (w.successful b d z n choose s accept).card := by
  apply w.class_bound b d z n choose again fs s accept
  intro T ht out ha g
  obtain ⟨fee,upper,cost⟩ := price T ht out ha g
  let a := w.menus b T d g
  let u := w.summary b T d g again fs
  let E := (w.build a u).excluded
  have hn : (w.historyEvent b T d g again fs ∩ s).Nonempty := by
    refine ⟨T,?_⟩
    rw [mem_inter]
    exact ⟨w.self_member b T d g again fs,ht⟩
  apply weighted_class (box E) (w.historyEvent b T d g again fs) (w.historyPart b T d g again fs)
    s rfl (w.part_disjoint a u (fun _ _ => rfl)) hn
    (fun x => ∏ j, mass (x j) / norm (E j)) _ f fee cap upper cost
  exact fun x hx => w.conditional_count b T d g again fs s ⟨T,ht⟩ outside (x:=x) hx

#print axioms price_bound
end
end Uniform2754.Menu.Transport.QueueSite.Layout
