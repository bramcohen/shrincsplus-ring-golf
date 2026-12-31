import Uniform2752FinalPHistoryCard
import Uniform2752FinalPCstDefsV2
import Uniform2752FinalPDarkSurvival44
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths
open scoped Classical BigOperators NNRat
noncomputable section
theorem pinned4Card (k : Fin 3) (z : Reentry.Core k) (j : ℕ) (S : Finset (Reentry.Core k))
  (hP : Pinned4 k z j S) :
  (S.card : ℚ≥0) ≤ (2 : ℚ≥0) ^ 40 := by
 have h1 := card_le_keys (Reentry.routeOf k) Reentry.blank S 4 ((2 : ℚ) ^ 40) hP.2.1
 have hone : ((S.image (Reentry.blank : Reentry.Core k → Unit)).card : ℚ) ≤ 1 := by
  exact_mod_cast (card_le_one.mpr fun _ _ _ _ => rfl)
 have h2 : (S.card : ℚ) ≤ 1 * (2 : ℚ) ^ 40 :=
  h1.trans (mul_le_mul_of_nonneg_right hone (by positivity))
 rw [one_mul] at h2
 exact_mod_cast h2
def QuietSurvivorLink (k : Fin 3) : Prop :=
 ∀ (z : Reentry.Core k) (S : Finset (Reentry.Core k)), QuietHistory k z 11 S →
   S.card ≤ DarkSurvival44.darkSurvivorsMax (Event.width k) (7 - k.val)
theorem darkCert (k : Fin 3) :
  40 * DarkSurvival44.darkSurvivorsMax (Event.width k) (7 - k.val) ≤
   39 * (Event.width k - 1) * 2 ^ 44 := by
 revert k
 decide +kernel
theorem quietHistoryCard_eleven (k : Fin 3) (hlink : QuietSurvivorLink k)
  (z : Reentry.Core k) (S : Finset (Reentry.Core k))
  (hQ : QuietHistory k z 11 S) :
  (S.card : ℚ≥0) ≤ (39 / 40 : ℚ≥0) * ((Event.width k - 1 : ℕ) : ℚ≥0) * (2 : ℚ≥0) ^ 44 := by
 have hmax := hlink z S hQ
 have h40 : 40 * S.card ≤ 39 * (Event.width k - 1) * 2 ^ 44 :=
  (Nat.mul_le_mul_left 40 hmax).trans (darkCert k)
 generalize Event.width k - 1 = t at h40 ⊢
 have hq : (40 : ℚ) * (S.card : ℚ) ≤ 39 * (t : ℚ) * 2 ^ 44 := by exact_mod_cast h40
 rw [← NNRat.coe_le_coe]
 push_cast
 linarith
#print axioms pinned4Card
#print axioms darkCert
#print axioms quietHistoryCard_eleven
end
end Uniform2754.ChainDetailed.Product
