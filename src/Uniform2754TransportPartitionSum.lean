import Uniform2754TransportPartition
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550

theorem sum_classes {I : Type} [DecidableEq I] (s : Finset I) (C : Finset I → Prop)
    (covered : ∀ i, i ∈ s ↔ ∃ c, C c ∧ i ∈ c)
    (unique : ∀ c, C c → ∀ d, C d → ∀ i ∈ c, i ∈ d → c = d)
    (f : I → ℚ) (cap : ℚ) (localBound : ∀ c, C c → (∑ i ∈ c, f i) ≤ cap * c.card) :
    (∑ i ∈ s, f i) ≤ cap * s.card := by
  let classes := s.powerset.filter C
  have iff (c) : c ∈ classes ↔ C c := by
    simp only [classes,mem_filter,mem_powerset]
    exact ⟨And.right,fun hc => ⟨fun i hi => (covered i).mpr ⟨c,hc,hi⟩,hc⟩⟩
  have eq : s = classes.biUnion (fun c => c) := by
    ext i
    simp only [mem_biUnion,iff,covered i]
  have dis : Set.PairwiseDisjoint (↑classes : Set (Finset I)) (fun c => c) := by
    intro c hc d hd ne
    exact disjoint_left.mpr fun {i} hi hj => ne (unique c ((iff _).mp hc) d ((iff _).mp hd) i hi hj)
  rw [eq,sum_biUnion dis,card_biUnion dis,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun c hc => localBound c ((iff _).mp hc)

#print axioms sum_classes
end
end Uniform2754.Menu.Transport.QueueSite.Layout
