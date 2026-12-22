import Uniform2754OrderedStartOverflow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Batch OrderedViews
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start.Pooled


open _root_.Alias29.Digest (Ticket)

variable {n d : ℕ} {k : Fin 3} {x y : Ticket} {b : Bucket n}

theorem earlyQualification (hi : d ≤ 12) (h : qualifiesAt k y x d) :
    qualifiesAt k y x 12 := by
  unfold qualifiesAt at h ⊢
  dsimp only at h ⊢
  rw [Nat.sub_eq_zero_of_le hi] at h
  rcases h with h | ⟨t,ht,ok⟩
  · exact Or.inl h
  exact Or.inr ⟨t,mem_Ico.mpr ⟨Nat.zero_le _,lt_of_lt_of_le (mem_Ico.mp ht).2 hi⟩,ok⟩

theorem liveCap (hd : d % 4 = 0) (hi : d ≤ 28)
    (normal : ¬ overflow k boundaries y b)
    (A : Finset (Fin n)) (qual : ∀ i ∈ A, qualifiesAt k y (b i) d) :
    A.card ≤ 28 := by
  have mem : max 12 d ∈ boundaries := by
    simp only [boundaries,mem_insert,mem_singleton]
    omega
  have sub : A ⊆ univ.filter (fun i => qualifiesAt k y (b i) (max 12 d)) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases le_total d 12 with l | l
    · rw [max_eq_left l]
      exact earlyQualification l (qual i hi)
    rw [max_eq_right l]
    exact qual i hi
  by_contra bad
  exact normal ⟨_,mem,(show 29 ≤ A.card by omega).trans (card_le_card sub)⟩

#print axioms liveCap
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
