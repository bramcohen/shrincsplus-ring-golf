import Uniform2754ChainLateProofDpCheck
import Uniform2754ChainLateProofDpLink

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open _root_.Uniform2754.ProfileFit (crow_spec)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def tableMode : DpMode := fun j _ i _ =>
  !(j.val == 32 && i.val+1 == 28 || j.val == 33 && i.val+1 >= 27)

/-- This is the obligation of the forward recurrence certificate. -/
def InitialCovered (j : Fin 44) (k : Fin 3) (i : Fin 28) (weights : List ℕ) : Prop :=
  ∀ p ∈ LateCount.Full.grid (i.val+1),
    StopCover.Ranked.initialCost k p (tableMode j k i p)
      (StopCover.bankCost StopCover.wordBank) (i.val+1) j.val ≤
       (numeratorAt weights p : ℚ) / 2^256

theorem weightedCoeff_eq (weights : List ℕ) (n d : ℕ) (p : Profile) (hd : d ≤ n) :
    (weightedCoeff weights n d p : ℚ) =
      (numeratorAt weights p : ℚ) * (p.coeff n d * 2048^d) := by
  unfold weightedCoeff
  dsimp only
  split
  next h => simp [h]
  next => rw [Nat.cast_mul, crow_spec p n n d hd]

theorem total_le_tableMoment (j : Fin 44) (k : Fin 3) (i : Fin 28) (weights : List ℕ)
    (upper : InitialCovered j k i weights) (d : ℕ) (hd : d ≤ i.val+1) :
    LateCount.Full.total (LateCount.Full.grid (i.val+1))
      (StopCover.dpMass k (i.val+1) j.val (tableMode j k i)) k (i.val+1) j.val d ≤
      tableMoment weights k (i.val+1) j.val d := by
  unfold LateCount.Full.total tableMoment
  dsimp only
  rw [Nat.cast_sum, mul_sum, sum_div, sum_mul, sum_mul]
  apply sum_le_sum
  intro p hp
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper p hp) (Load.capPos k))
    (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (p.quoteNN k (i.val+1) j.val d))) ?_
  rw [weightedCoeff_eq weights _ d p hd, Profile.quote, div_pow]
  exact le_of_eq (by field_simp)

theorem tableDegree_eq (h m : ℕ) : tableDegree h m = degree h m := by
  unfold tableDegree degree trim
  split_ifs <;> rfl

theorem tableSizes_eq (n h : ℕ) (c : Fin 9) : tableSizes n h c = sizes n h c := by
  ext m
  simp only [tableSizes, sizes, mem_filter, tableDegree_eq]

theorem dpBill_le_table (j : Fin 44) (k : Fin 3) (i : Fin 28) (weights : List ℕ)
    (upper : InitialCovered j k i weights) :
    dpBill tableMode j k i ≤ tableBill j k i weights := by
  unfold dpBill profileBill tableBill
  dsimp only
  apply sum_le_sum
  intro c _
  by_cases h : ordered j c
  · rw [if_pos h]
    unfold ordered at h
    rw [if_pos h]
  rw [if_neg h]
  unfold ordered at h
  rw [if_neg h]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold scale Load.commonPrice Load.common; positivity)
  unfold projectedBill
  rw [tableSizes_eq]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  apply sum_le_sum
  intro m hm
  rw [tableDegree_eq]
  exact mul_le_mul_of_nonneg_left
    (total_le_tableMoment j k i weights upper _ (mem_filter.mp hm).2.2) (Nat.cast_nonneg _)

theorem verifiedDpRow {j : Fin 44} {k : Fin 3} {i : Fin 28} {weights : List ℕ} {ticks : ℕ}
    (upper : InitialCovered j k i weights) (ok : checkDpRow j k i weights ticks = true) :
    dpBill tableMode j k i ≤ (ticks : ℚ) :=
  (dpBill_le_table j k i weights upper).trans (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)

#print axioms verifiedDpRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
