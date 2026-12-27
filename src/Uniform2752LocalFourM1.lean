import Uniform2752LocalFourNatural
import Uniform2752PhysicalFour

/-! Statement and proofs; built by the lead before landing.

LocalFour, the M1 composition. The retained sum is bounded by `actualFour_total`
(`retain_natural`: `∑ retainedAt ≤ D + T + 123/1000` with `D`, `T` the direct and terminal bounds at the
shared joint table and the natural deck, no `Current`). With the interior budget `I` and the late
bound `L` it gives, by `lowBill exactValid`, `charge S (smallBill deepRate) ≤ s * lo` with
`lo = F + 123/1000 + I + L + 9.199` (`F = D + T`), and with `paired_candidate` the low charge
`lowCharge S` (paired plus small deep) is at most `10375` when `F ≤ 1590`, `I ≤ 2034`, `L ≤ 1087`
(`m1_le_10375`, `m1_natural`), and at most `9622.938094936` at the Walk row figures
(`m1_walk`, `m1_natural_walk`: `D ≤ 958.914184783`, `T ≤ 105.096406426`, `I ≤ 2132570680/2^20`,
`L ≤ 1139739434/2^20`). Named hypotheses: `direct`, `terminal`, `budget`, `late`, the sheet scale. -/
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

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex.Wide Reentry.Partial.Flex.Wide.History2754 Reentry.Partial.Flex.Wide.History2754.Witness
open Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)

namespace Bulk

theorem retain_natural {unit : ℕ} (hu : 0 < unit) {D T : ℚ}
    (direct : directPrice unit
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤ D)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T) :
    (∑ i : Fin 26, retainedAt i) ≤ D + T + 123/1000 := by
  have h := actualFour_total hu direct terminal
  rw [retained_exact] at h
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mp h

theorem m1_natural {unit : ℕ} (hu : 0 < unit) {D T I L : ℚ}
    (S : Reentry.Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (direct : directPrice unit
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤ D)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T)
    (budget : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.interiorSum ≤ I)
    (late : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ L)
    (hw : D + T ≤ 1590) (hI : I ≤ 2034) (hL : L ≤ 1087) :
    Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lowCharge S ≤ 10375 :=
  Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.m1_le_10375 S hS
    (retain_natural hu direct terminal) budget late hw hI hL

theorem m1_natural_walk {unit : ℕ} (hu : 0 < unit) {D T I L : ℚ}
    (S : Reentry.Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (direct : directPrice unit
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤ D)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T)
    (budget : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.interiorSum ≤ I)
    (late : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ L)
    (hD : D ≤ 958914184783/10^9) (hT : T ≤ 105096406426/10^9)
    (hI : I ≤ 2132570680/1048576) (hL : L ≤ 1139739434/1048576) :
    Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lowCharge S ≤
      9622938094936/10^9 :=
  Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.m1_walk S hS
    (retain_natural hu direct terminal) budget late (by linarith only [hD, hT]) hI hL

#print axioms retain_natural
#print axioms m1_natural
#print axioms m1_natural_walk
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
