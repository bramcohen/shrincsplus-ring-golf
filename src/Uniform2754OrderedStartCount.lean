import Uniform2754OrderedStartPivot

namespace Uniform2754.OrderedStart.Pivot
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {I : Type} [DecidableEq I] {Q R : Finset I}

def copies (q h r : ℕ) := if r ≤ h then (q-r).choose (h-r) else 0

theorem count (h : ℕ) (sub : R ⊆ Q) :
    ((Q.powersetCard h).filter (fun S => R ⊆ S)).card = copies Q.card h R.card := by
  unfold copies
  split
  next hr =>
    rw [←card_sdiff_of_subset sub,←card_powersetCard]
    apply card_bij (fun S _ => S \ R)
    · intro S hS
      obtain ⟨hs,rs⟩ := mem_filter.mp hS
      obtain ⟨sq,se⟩ := mem_powersetCard.mp hs
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff sq (Subset.refl _),
        (card_sdiff_of_subset rs).trans (by rw [se])⟩
    · intro S hS T hT eq
      have rs := (mem_filter.mp hS).2
      have rt := (mem_filter.mp hT).2
      rw [←sdiff_union_of_subset rs,←sdiff_union_of_subset rt,eq]
    intro T hT
    obtain ⟨tq,te⟩ := mem_powersetCard.mp hT
    have dis : Disjoint T R := disjoint_left.mpr fun i hi => (mem_sdiff.mp (tq hi)).2
    refine ⟨T ∪ R,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (tq.trans sdiff_subset) sub,?_⟩,subset_union_right⟩,?_⟩
    · rw [card_union_of_disjoint dis,te,Nat.sub_add_cancel hr]
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun e => e.1.resolve_right e.2,fun hi => ⟨.inl hi,disjoint_left.mp dis hi⟩⟩
  next hr =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨s,r⟩ := mem_filter.mp hs
    exact hr ((card_le_card r).trans_eq (mem_powersetCard.mp s).2)

theorem total (Q : Finset I) (h : ℕ) (x : I → ℚ) :
    ∑ S ∈ Q.powersetCard h, factor x S =
      (Q.card.choose h : ℚ) + ∑ R ∈ subsets Q, copies Q.card h R.card * extra x R := by
  unfold factor
  rw [sum_add_distrib,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
  have eq (S : Finset I) (hs : S ∈ Q.powersetCard h) :
      subsets S = (subsets Q).filter fun R => R ⊆ S := by
    ext R
    simp only [subsets,mem_filter,mem_powerset]
    exact ⟨fun e => ⟨⟨e.1.trans (mem_powersetCard.mp hs).1,e.2⟩,e.1⟩,
      fun e => ⟨e.2,e.1.2⟩⟩
  congr 1
  calc
    _ = ∑ S ∈ Q.powersetCard h, ∑ R ∈ subsets Q,
          if R ⊆ S then extra x R else 0 := by
      apply sum_congr rfl
      intro S hs
      rw [eq S hs,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro R hr
      rw [←sum_filter,sum_const,nsmul_eq_mul,count h (mem_powerset.mp (mem_filter.mp hr).1)]

#print axioms total
end
end Uniform2754.OrderedStart.Pivot
