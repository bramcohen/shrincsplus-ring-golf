import Uniform2754Policy
import Alias29LiteralBridge
import Alias29InitialScore
import Alias29SafetyBundle
import Alias29HeavySum
set_option autoImplicit false

/-! UNTESTED port of amine `Uniform2754ReplayCore`.  Drops `Uniform2754FullPrice` (on no ref) and
`Uniform2754MarginDefs`.  The two generated objects of FullPrice become structure parameters of `FullSheet`:
`lit k i = (fullEarlyLiteral k i)` (finishAt values at 0 and 16) and `price m k i = fullEarlyPrice m k i`, tied by the
field `price_eq` (the shape the original `exact mul_le_mul_of_nonneg_left ...` used by defeq).  Nothing is
invented: the 2,752 sheet supplies `lit` and `price`.  RISK: `price_eq` guesses the cast shape of
`initialBill`'s bound; adjust the cast if `rw [price_eq]` leaves a mismatch.  Proof bodies otherwise copied. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy.Replay2752
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 70000

structure FullSheet where
  lit : ℕ → ℕ → ℕ × ℕ
  price : Bool → Fin 3 → Fin 28 → ℚ
  price_eq : ∀ (m : Bool) (k : Fin 3) (i : Fin 28), price m k i =
    Load.unitCap k * (((if m then (lit k.val i.val).1 else (lit k.val i.val).2 : ℕ) : ℚ) /
      (Event.width k : ℚ) ^ (i.val + 1))

variable (F : FullSheet)

def rowOK (i : Fin 28) := ∀ k : Fin 3, baseFits (Event.width k) (i.val+1) ∧
  Integer.Recover.finishAt (Event.width k) (i.val+1) 0 = (F.lit k.val i.val).1 ∧
  Integer.Recover.finishAt (Event.width k) (i.val+1) 16 = (F.lit k.val i.val).2

variable (use : Fin 28 → Bool)
def replayPlan : Plan := fun k i => if use i then candidatePlan k i else Reentry.candidatePlan k i
def replayPrice (m : Bool) : Rates := fun k i =>
  if use i then F.price m k i else literalPrice m k i

def replayOK := ∀ i, use i = true → SizeBundle (i.val+1) ∧ rowOK F i

def Legacy : Prop := ∀ i : Fin 28, use i = false →
  Reentry.SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i

theorem replayCertifiedL (proof : replayOK F use) (leg : Legacy use) : Certified (replayPlan use) where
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

theorem replayTablesL (proof : replayOK F use) (leg : Legacy use) :
    tableCost (quoteFirst (replayPlan use)) ≤ tableCost (replayPrice F use true) ∧
    tableCost (quoteOwners (replayPlan use)) ≤ tableCost (replayPrice F use false) := by
  constructor <;> apply tableMono <;> intro k i
  · by_cases on : use i = true
    · have e := initialBill _ _ 0 ((proof i on).2 k).1 (by omega)
      rw [((proof i on).2 k).2.1] at e
      simp only [replayPrice,quoteFirst,replayPlan,if_pos on,candidatePlan]
      rw [F.price_eq]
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
      rw [F.price_eq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
        (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
    · have hoff : use i = false := by simpa using on
      have h := (leg i hoff).2 k
      have e := Reentry.initialBill _ _ 16 h.fits (by omega)
      rw [h.values.2] at e
      simp only [replayPrice,quoteOwners,replayPlan,if_neg on,Reentry.candidatePlan]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e
        (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)

/-- The byte-target-free reduction: every replay set works once all 28 Alias29 load rows hold. -/
theorem legacy_of_rows (rows : ∀ i : Fin 28, Reentry.SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i) :
    Legacy use := fun i _ => rows i

#print axioms replayCertifiedL
#print axioms replayTablesL
#print axioms legacy_of_rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy.Replay2752
