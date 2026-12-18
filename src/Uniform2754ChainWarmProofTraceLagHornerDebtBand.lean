import Uniform2754ChainWarmProofTraceLagHornerInvoiceNat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}
open WarmCore.Intake.Light.Lag.Horner.Choice.Pool (payout payoutEq cover)

private theorem powers (a t : ℕ) :
    (1+(a:ℕ[X])*Polynomial.X)^t = ∑ j ∈ range (t+1), Polynomial.C (t.choose j*a^j)*Polynomial.X^j := by
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro j _
  have ce (z : ℕ) : Polynomial.C z = (z:ℕ[X]) := by simpa only [Nat.cast_id] using Polynomial.C_eq_natCast (R:=ℕ) z
  rw [mul_pow,map_mul,map_pow,ce,ce,one_pow]
  ring

private theorem splitPayout (n t i : ℕ) :
    payout n t i =
    ∑ j ∈ range (min n t+1), ∑ k ∈ range (n-min n t+1),
      if j+k=i then ((min n t).choose j*4^j)*((n-min n t).choose k*2^k) else 0 := by
  rw [payoutEq,Lag.Horner.Choice.Pool.cover,show (4:ℕ[X])=((4:ℕ):ℕ[X]) by norm_num,
    show (2:ℕ[X])=((2:ℕ):ℕ[X]) by norm_num,powers,powers,sum_mul,finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro k _
  rw [mul_mul_mul_comm,←pow_add,←map_mul,coeff_C_mul_X_pow]
  simp [eq_comm]

theorem bandPayout (n t : ℕ) (F : ℕ → ℚ) :
    banded n (min n t) F = ∑ i ∈ range (n+1), (payout n t i : ℚ) * F i := by
  simp only [banded,lift,Cohorts.scan,splitPayout,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hj hk
  rw [sum_eq_single_of_mem (j+k) (mem_range.mpr (by omega)),if_pos rfl]
  · simp only [Cohorts.unit,Nat.zero_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  intro i _ hi
  rw [if_neg (Ne.symm hi),Nat.cast_zero,zero_mul]

#print axioms bandPayout
