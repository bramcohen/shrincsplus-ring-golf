import Uniform2752PhysicalFour

/-! Physical low-charge bounds from a supplied retained-mass bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The interior budget: the cost of the exact rows. -/
def interiorSum : ℚ := ∑ i, cost exactRows i

/-- The late edge in the scale of the budget. -/
def lateSum : ℚ := Edge.late * 10^6

/-- The paired charge plus the small deep charge. -/
def lowCharge (S : Ledger2752.Sheet) : ℚ :=
  Ledger2752.charge S (smallBill pairedRate) + Ledger2752.charge S (smallBill deepRate)

theorem deep_le {F I L lo : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (balance : F + 123/1000 + I + L + 9199/1000 ≤ lo) :
    Ledger2752.charge S (smallBill deepRate) ≤ 5713/4002 * lo := by
  have h := lowBill exactValid budget late retain balance
  have h2 := (le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)).mp h
  unfold Ledger2752.charge
  rw [hS]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

theorem m1_le_10375 {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 1590) (hI : I ≤ 2034) (hL : L ≤ 1087) :
    lowCharge S ≤ 10375 := by
  have d := deep_le S hS retain budget late (le_refl (F + 123/1000 + I + L + 9199/1000))
  have p := paired_candidate S hS
  have hlo : F + 123/1000 + I + L + 9199/1000 ≤ 4720322/1000 := by linarith only [hF, hI, hL]
  have m := mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 5713/4002)
  unfold lowCharge
  linarith only [d, p, m]

theorem m1_walk {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 958914184783/10^9 + 105096406426/10^9)
    (hI : I ≤ 2132570680/1048576) (hL : L ≤ 1139739434/1048576) :
    lowCharge S ≤ 9622938094936/10^9 := by
  have d := deep_le S hS retain budget late (le_refl (F + 123/1000 + I + L + 9199/1000))
  have p := paired_candidate S hS
  have hlo : F + 123/1000 + I + L + 9199/1000 ≤
      958914184783/10^9 + 105096406426/10^9 + 123/1000 + 2132570680/1048576 +
        1139739434/1048576 + 9199/1000 := by linarith only [hF, hI, hL]
  have m := mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 5713/4002)
  unfold lowCharge
  linarith only [d, p, m]

#print axioms deep_le
#print axioms m1_le_10375
#print axioms m1_walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
