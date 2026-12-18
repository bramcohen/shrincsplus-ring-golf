import Uniform2754CarrierGuardExact
import Uniform2754HighEndpointMomentRow
/-!
`GuardProjectedSound` from the one probability-side obligation (amine-s1).  DRAFT, UNTESTED (not built).

`GuardExact.GuardProjectedSound` is `Link.ProjectedSound`'s cell inequality at j = 25, class 8, weight 1, target `Load.unitCap`.
`Link.classReviewCell` (ClassEightReview) already holds at every date `j ≤ 34` and every class, so nothing changes on the review side:
the guard cell is the same lemma at a different date.  What was missing is only the packaging at j = 25 (`Link.Cell` starts at 26):
this file, in the shape of `Link.projectedSound_of_rows`, takes the prefix-cover / mass obligation `MassBound` of each guard load as an
explicit hypothesis, the moment row being `unitCap k * guardMom u q` (so that the review's target is 1 and `unitCap` sits inside the row,
as in `classReviewCell`).  No `sorry`.  `MassBound` is unproved for every cell, endpoint cells included: it is the single remaining obligation.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace GuardExact
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section

/-- Scaling the moment row scales the review's price (target 1). -/
theorem reviewProjected_scale (c : ℚ) (M : ℕ → ℚ) (n j sz : ℕ) :
    Forest.Physical.Link.reviewProjected 1 (fun d => c * M d) n j sz =
      c * Forest.Physical.Link.reviewProjected 1 M n j sz := by
  simp only [Forest.Physical.Link.reviewProjected,one_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

/-- Every guard load is within the range of the review lemmas. -/
theorem guardQ_le : ∀ g ∈ _root_.Uniform2754.CarrierGuardContact.guardPrices, g.q ≤ 77 := by
  decide +kernel

/-- **`GuardProjectedSound` from `MassBound`** at each of the 129 guard loads, class 8, date 25. -/
theorem guardProjectedSound_of_mass
    (mass : ∀ g ∈ _root_.Uniform2754.CarrierGuardContact.guardPrices,
      Forest.Physical.Link.MassBound (_root_.Uniform2754.CarrierStopTable.widthIndex g.u) g.q 25
        (fun d => Load.unitCap (_root_.Uniform2754.CarrierStopTable.widthIndex g.u) * guardMom g.u g.q d)) :
    GuardProjectedSound := by
  intro g hg
  obtain ⟨I,s,v,cover,upper⟩ := mass g hg
  have hM : ∀ d ≤ g.q, 0 ≤ Load.unitCap (_root_.Uniform2754.CarrierStopTable.widthIndex g.u) *
      guardMom g.u g.q d := fun d _ =>
    mul_nonneg (unitCap_pos _).le (guardMom_nonneg _ _ _)
  have c := classReviewCell (k := _root_.Uniform2754.CarrierStopTable.widthIndex g.u) (n := g.q)
    (j := 25) 8 (guardQ_le g hg) (by norm_num) s v cover _ upper hM
  rw [reviewProjected_scale] at c
  exact c

#print axioms guardProjectedSound_of_mass
end
end GuardExact
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
