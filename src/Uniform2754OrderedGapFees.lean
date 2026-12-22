import Uniform2754OrderedGapInvoice
import Uniform2754ChainRepairGapDatedPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Cover Batch Direct RepairTotal
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def tailFee (k : Fin 3) (n : ℕ) :=
  if Active k n then 2 * (quote58 k.val n).1 + 24 * (quote58 k.val n).2 else 0

def gapFee (k : Fin 3) (n : ℕ) := Dated.plan k n + tailFee k n

theorem tailFee_sum : RepairTotal.ticks tailFee = 60120 := by
  unfold RepairTotal.ticks tailFee
  simp only [Active]
  decide +kernel

theorem gapFee_sum : RepairTotal.ticks gapFee = 501814397 := by
  unfold RepairTotal.ticks gapFee
  simp only [sum_add_distrib]
  exact congrArg₂ Nat.add Dated.summed tailFee_sum

private theorem take_fee (a : List ℕ) (m : ℕ) :
    (∑ j ∈ range m, a[j]?.getD 0) ≤ a.sum := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    cases a with
    | nil => simp
    | cons x xs => simpa [add_comm] using Nat.add_le_add_right (ih xs) x

private theorem tail_dates (x y : ℕ) :
    (∑ j : Fin 44, if j.val < 26 then (if j.val < 2 then x else y) else 0) =
      2*x + 24*y := by
  have h : ∀ j : Fin 44,
      (if j.val < 26 then (if j.val < 2 then x else y) else 0) =
      (if j.val < 2 then 1 else 0) * x + (if 2 ≤ j.val ∧ j.val < 26 then 1 else 0) * y := by
    intro j
    split_ifs <;> omega
  simp only [h,sum_add_distrib,← sum_mul]
  congr 2

theorem schedule_covered (book : ℕ → ℕ → List ℕ)
    (lines : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n → ∀ j, j < 26 →
      smallGap k n j ≤ (((book k.val n)[j]?.getD 0 : ℕ) : ℚ) / 2^20) :
    EarlyGap (fun k n => (book k.val n).sum + tailFee k n) := by
  intro k n lo hi a
  let row := book k.val n
  let charge := fun j : Fin 44 => row[j.val]?.getD 0 +
    (if j.val < 26 then dateTicks k n j.val else 0)
  have paid : ∑ j : Fin 44, charge j ≤ row.sum + tailFee k n := by
    simp only [charge,sum_add_distrib,dateTicks,tail_dates,tailFee,if_pos a]
    refine Nat.add_le_add_right ?_ _
    rw [Fin.sum_univ_eq_sum_range (fun j => row[j]?.getD 0)]
    exact take_fee row 44
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr paid : ((∑ j, charge j : ℕ) : ℚ) ≤ _) (by positivity : (0:ℚ) ≤ 2^20))
  rw [Nat.cast_sum,sum_div]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j.val < 26
  · simp only [if_pos h,charge,Nat.cast_add,add_div]
    exact add_le_add (lines k n lo hi a j.val h) le_rfl
  rw [if_neg h]
  positivity

theorem gapFee_covered
    (lines : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n → ∀ j, j < 26 →
      smallGap k n j ≤ (((Dated.book k.val n)[j]?.getD 0 : ℕ) : ℚ) / 2^20) :
    EarlyGap gapFee :=
  schedule_covered Dated.book lines

#print axioms gapFee_sum
#print axioms gapFee_covered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
