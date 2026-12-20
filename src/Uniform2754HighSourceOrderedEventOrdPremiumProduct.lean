import Uniform2754HighSourceOrderedEventOrdPremiumMask

/-! The cost of covering all missing days under the independent model. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem mask_superset (p : D → ℚ) (S : Finset D) :
    (∑ T : Finset D, if S ⊆ T then maskMass p T else 0) = ∏ d ∈ S, p d := by
  let u := fun d => if d ∈ S then (0 : ℚ) else 1 - p d
  have e : (univ : Finset D).powerset = univ := by ext; simp
  have h := prod_add p u univ
  rw [e] at h
  apply Eq.trans _ (h.symm.trans ?_)
  · apply sum_congr rfl
    intro T _
    by_cases hs : S ⊆ T
    · rw [if_pos hs,maskMass]
      congr 1
      apply prod_congr rfl
      intro d hd
      exact (if_neg (fun hmem => (mem_sdiff.mp hd).2 (hs hmem))).symm
    · rw [if_neg hs]
      obtain ⟨d,hd,hdt⟩ := not_subset.mp hs
      have hz : ∏ i ∈ univ \ T, u i = 0 :=
        prod_eq_zero (mem_sdiff.mpr ⟨mem_univ d,hdt⟩) (by simp [u,hd])
      rw [hz,mul_zero]
  · rw [← prod_subset (subset_univ S) (f := fun d => p d + u d)
        (by intro d _ hd; simp [u,hd])]
    apply prod_congr rfl
    intro d hd
    simp [u,hd]

#print axioms mask_superset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
