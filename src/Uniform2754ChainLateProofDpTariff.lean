import Uniform2754ChainLateProofRowLimit
import Uniform2754LateRowParts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- Price all projected classes at once, with the profile mass factored out. -/
def profileTariff (j : Fin 44) (k : Fin 3) (i : Fin 28) (p : LateCount.Full.Profile) : ℚ :=
  ∑ c : Fin 9, if ordered j c then 0 else scale k i *
    projectedBill (i.val+1) j.val (span j.val) c (fun d => 2 * p.quote k (i.val+1) j.val d)

theorem tariff_nn (j : Fin 44) (k : Fin 3) (i : Fin 28) (p : LateCount.Full.Profile) :
    0 ≤ profileTariff j k i p := by
  apply sum_nonneg
  intro c _
  split
  · exact le_rfl
  apply mul_nonneg (by unfold scale Load.commonPrice Load.common; positivity)
  unfold projectedBill
  apply mul_nonneg _ (by unfold leafFactor; positivity)
  exact sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (p.quoteNN ..))

theorem tariff_sum (j : Fin 44) (k : Fin 3) (i : Fin 28)
    (mass : LateCount.Full.Profile → ℚ) :
    profileBill j k i mass =
      ∑ p ∈ LateCount.Full.grid (i.val+1), profileTariff j k i p * mass p := by
  unfold profileBill profileTariff
  simp only [sum_mul]
  rw [sum_comm (s := LateCount.Full.grid (i.val+1))]
  apply sum_congr rfl
  intro c _
  by_cases h : ordered j c
  · simp [h]
  simp only [if_neg h, projectedBill, LateCount.Full.total, mul_sum, sum_mul]
  rw [sum_comm (s := LateCount.Full.grid (i.val+1))]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  ring

def censusCharge (j : Fin 44) (k : Fin 3) (i : Fin 28) : ℚ :=
  ∑ p ∈ LateCount.Full.grid (i.val+1),
    profileTariff j k i p * LateCount.Full.census k (Nat.succ_pos i.val) j.isLt p

theorem projected_le_censusCharge (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    projected j k i ≤ censusCharge j k i := by
  unfold censusCharge
  rw [← tariff_sum]
  exact profileLimit j k i _ fun _ _ => le_rfl

theorem projFits_of_tariff (B : Budget)
    (pay : ∀ j k i, Row j i → needsProjection j i → censusCharge j k i ≤ B.proj j k i) :
    ProjFits B := by
  intro j k i r
  by_cases np : needsProjection j i
  · exact (projected_le_censusCharge j k i).trans (pay j k i r np)
  rw [projectedZero j k i r.1 np]
  exact Nat.cast_nonneg _

#print axioms tariff_nn
#print axioms tariff_sum
#print axioms projFits_of_tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
