import Uniform2754Policy
import Uniform2754Reprice
import Alias29Settled
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 70000

/-- The changed inputs are the two adjacent loads 17 and 18, indexed from zero. -/
def Values (i : Fin 28) := ∀ k : Fin 3,
  Integer.Recover.finishAt (Event.width k) (i.val+1) 0 = (earlyLiteral k.val i.val).1 ∧
  Integer.Recover.finishAt (Event.width k) (i.val+1) 16 = (earlyLiteral k.val i.val).2

def mixedPlan : Plan := fun k i =>
  if i=16 ∨ i=17 then candidatePlan k i else Reentry.candidatePlan k i

theorem sameLiteral : ∀ (k : Fin 3) (i : Fin 28), ¬(i=16 ∨ i=17) →
    literal k.val i.val = earlyLiteral k.val i.val := by decide +kernel

theorem mixedCertified (s17 : SizeBundle 17) (s18 : SizeBundle 18) : Certified mixedPlan where
  nz := by
    intro k i b hb z j
    unfold mixedPlan
    split
    · exact posPrice .. 
    · exact selectedPlan.nz k i b hb z j
  step := by
    intro k i b hb
    unfold mixedPlan
    split
    next on =>
      have sizes : SizeBundle (i.val+1) := by
        rcases on with rfl|rfl
        · exact s17
        · exact s18
      have h := @actualStep (Fin (i.val+1)) _ _ b (Event.width k) (widthOK k) hb
        (by rw [Fintype.card_fin];omega) (by
          rw [Fintype.card_fin]
          exact fun _ hu => bundleVerified sizes hu)
      rw [Fintype.card_fin] at h
      exact @h
    exact selectedPlan.step k i b hb
  last := by
    intro k i z j hj
    unfold mixedPlan
    split
    · unfold candidatePlan price
      rw [if_pos rfl]
      exact le_max_right _ _
    · exact selectedPlan.last k i z j hj

theorem mixedInitial (v17 : Values 16) (v18 : Values 17) (k : Fin 3) (i : Fin 28) (r : ℕ)
    (hr : r=0 ∨ r=16) :
    (∑ j ∈ range (i.val+1+1), ((i.val+1).choose j : ℚ) *
      (((Event.width k-1:ℕ):ℚ)^(i.val+1-j) * mixedPlan k i 0 (zeroState j) r))
    ≤ dyad (if r=0 then (earlyLiteral k.val i.val).1 else (earlyLiteral k.val i.val).2) := by
  have h := fullTable k i
  by_cases on : i=16 ∨ i=17
  · have v : Values i := by rcases on with rfl|rfl; exact v17; exact v18
    have e := initialBill _ _ r h.fits (by omega)
    simp only [mixedPlan,if_pos on,candidatePlan]
    rcases hr with rfl|rfl
    · rw [(v k).1] at e
      exact e
    · rw [(v k).2] at e
      exact e
  have e := Reentry.initialBill _ _ r h.fits (by omega)
  simp only [mixedPlan,if_neg on,Reentry.candidatePlan,←sameLiteral k i on]
  rcases hr with rfl|rfl
  · rw [h.values.1] at e
    exact e
  · rw [h.values.2] at e
    exact e

theorem mixed (s17 : SizeBundle 17) (s18 : SizeBundle 18) (v17 : Values 16) (v18 : Values 17) :
    Certified mixedPlan ∧ tableCost (quoteFirst mixedPlan) ≤ tableCost (earlyPrice true) ∧
    tableCost (quoteOwners mixedPlan) ≤ tableCost (earlyPrice false) := by
  refine ⟨mixedCertified s17 s18,tableMono ?_,tableMono ?_⟩
  · intro k i
    have e := mixedInitial v17 v18 k i 0 (Or.inl rfl)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
      (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
  · intro k i
    have e := mixedInitial v17 v18 k i 16 (Or.inr rfl)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
      (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)

#print axioms mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
