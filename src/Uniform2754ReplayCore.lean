import Uniform2754FullPrice
import Uniform2754MarginDefs
import Uniform2754Policy
import Alias29LiteralBridge
import Alias29InitialScore
import Alias29SafetyBundle
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 70000

def rowOK (i : Fin 28) := ∀ k : Fin 3, baseFits (Event.width k) (i.val+1) ∧
  Integer.Recover.finishAt (Event.width k) (i.val+1) 0 = (fullEarlyLiteral k.val i.val).1 ∧
  Integer.Recover.finishAt (Event.width k) (i.val+1) 16 = (fullEarlyLiteral k.val i.val).2

variable (use : Fin 28 → Bool)
def replayPlan : Plan := fun k i => if use i then candidatePlan k i else Reentry.candidatePlan k i
def replayPrice (m : Bool) : Rates := fun k i =>
  if use i then fullEarlyPrice m k i else literalPrice m k i

def replayOK := ∀ i, use i = true → SizeBundle (i.val+1) ∧ rowOK i

def Legacy : Prop := ∀ i : Fin 28, use i = false →
  Reentry.SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i

theorem replayCertifiedL (proof : replayOK use) (leg : Legacy use) : Certified (replayPlan use) where
  nz := by
    intro k i b hb z j
    unfold replayPlan
    split
    · exact posPrice ..
    · exact Reentry.posPrice ..
  step := by
    intro k i b hb
    unfold replayPlan
    split
    next on =>
      have h := @actualStep (Fin (i.val+1)) _ _ b (Event.width k) (widthOK k) hb
        (by rw [Fintype.card_fin];omega) (by
          rw [Fintype.card_fin]
          exact fun _ hu => bundleVerified (proof i on).1 hu)
      rw [Fintype.card_fin] at h
      exact @h
    next off =>
      have hoff : use i = false := by simpa using off
      have h := @Reentry.actualStep (Fin (i.val+1)) _ _ b (Event.width k) (widthOK k) hb
        (by rw [Fintype.card_fin];omega) (by
          rw [Fintype.card_fin]
          exact fun _ hu => Reentry.bundleVerified (leg i hoff).1 hu)
      rw [Fintype.card_fin] at h
      unfold Reentry.candidatePlan
      exact @h
  last := by
    intro k i z j hj
    unfold replayPlan
    split
    · unfold candidatePlan price
      rw [if_pos rfl]
      exact le_max_right _ _
    · unfold Reentry.candidatePlan Reentry.price
      rw [if_pos rfl]
      exact le_max_right _ _

theorem replayTablesL (proof : replayOK use) (leg : Legacy use) :
    tableCost (quoteFirst (replayPlan use)) ≤ tableCost (replayPrice use true) ∧
    tableCost (quoteOwners (replayPlan use)) ≤ tableCost (replayPrice use false) := by
  constructor <;> apply tableMono <;> intro k i
  · by_cases on : use i = true
    · have e := initialBill _ _ 0 ((proof i on).2 k).1 (by omega)
      rw [((proof i on).2 k).2.1] at e
      simp only [replayPrice,quoteFirst,replayPlan,if_pos on,candidatePlan]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
        (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
    · have hoff : use i = false := by simpa using on
      have h := (leg i hoff).2 k
      have e := Reentry.initialBill _ _ 0 h.fits (by omega)
      rw [h.values.1] at e
      simp only [replayPrice,quoteFirst,replayPlan,if_neg on,Reentry.candidatePlan]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
        (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
  · by_cases on : use i = true
    · have e := initialBill _ _ 16 ((proof i on).2 k).1 (by omega)
      rw [((proof i on).2 k).2.2] at e
      simp only [replayPrice,quoteOwners,replayPlan,if_pos on,candidatePlan]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
        (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
    · have hoff : use i = false := by simpa using on
      have h := (leg i hoff).2 k
      have e := Reentry.initialBill _ _ 16 h.fits (by omega)
      rw [h.values.2] at e
      simp only [replayPrice,quoteOwners,replayPlan,if_neg on,Reentry.candidatePlan]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
        (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
#print axioms replayCertifiedL
#print axioms replayTablesL
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
