import Uniform2754IncompletePrefixCylinder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem

private theorem disjointMass {ι Ω : Type} [Fintype ι] [Fintype Ω]
    (P : ι → Ω → Prop) (E : Ω → Prop) (sub : ∀ i x, P i x → E x)
    (uniq : ∀ i j x, P i x → P j x → i = j) :
    ∑ i, probability (P i) ≤ probability E := by
  unfold probability avg
  rw [←sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases h : ∃ i, P i x
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [Masks.ind,hi,sub i x hi]
    intro j _ ne
    exact if_neg (fun e => ne (uniq j i x e hi))
  have zero (i : ι) : Masks.ind (P i x) = 0 := if_neg (not_exists.mp h i)
  rw [sum_eq_zero fun i _ => zero i]
  unfold Masks.ind
  split <;> norm_num

theorem populationBound (d : ↥(Layout.catalog j k L q)) :
    ∑ s : ↥(snapshots j k q), (primary (d,s)).mass ≤ probability (population d) := by
  simp_rw [massEq]
  refine disjointMass _ _ (fun _ _ e => belongs e) ?_
  intro s u z a b
  exact Subtype.ext ((identify a).symm.trans (identify b))

#print axioms populationBound
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
