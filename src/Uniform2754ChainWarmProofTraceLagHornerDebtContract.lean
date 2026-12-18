import Uniform2754ChainWarmProofTraceLagHornerConclude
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

open Lag.Horner.Choice.Pool (payout)

def firstDebt (q : ℕ) (W : ℕ → ℕ) (m : Mask) (k j : ℕ) :=
  ∑ l ∈ range (q+1), if l ≤ k ∧ k-l < 26 then
    W l * payout (q-l) 2 (k-l) * frontMax m l (k-l) j else 0

def grossDebt (q : ℕ) (W : ℕ → ℕ) (d : Fin 4) :=
  ∑ k ∈ range (q+1),∑ m ∈ Bands.first d,∑ j ∈ range (k+1),
    firstDebt q W m k j * lateTotal q d k j m

private theorem diagonals (q l : ℕ) (h : l ≤ q) (f : ℕ → ℕ → ℕ) :
    ∑ a ∈ range (q-l+1), f (l+a) a =
      ∑ k ∈ range (q+1), if l ≤ k then f k (k-l) else 0 := by
  conv_rhs => rw [show q+1=l+(q-l+1) by omega,sum_range_add]
  rw [sum_eq_zero (s:=range l),zero_add]
  · apply sum_congr rfl
    intro a _
    rw [if_pos (by omega),Nat.add_sub_cancel_left]
  intro k hk
  have := mem_range.mp hk
  rw [if_neg (by omega)]

theorem debtFold (q : ℕ) (W : ℕ → ℕ) (d : Fin 4) :
    ∑ l ∈ range (q+1), W l * earlyTotal q d l = grossDebt q W d := by
  simp only [earlyTotal,mul_sum,grossDebt,firstDebt,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro m _
  conv_rhs =>
    arg 2
    ext k
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  have h : l ≤ q := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [diagonals q l h (fun k a => W l * (payout (q-l) 2 a *
    (if a<26 then ∑ j ∈ range (k+1),frontMax m l a j * lateTotal q d k j m else 0)))]
  apply sum_congr rfl
  intro k _
  by_cases hk : l ≤ k
  · by_cases hc : k-l < 26
    · simp only [if_pos hk,if_pos hc,if_pos (And.intro hk hc),mul_sum,mul_assoc]
    simp [hc]
  simp [hk]

theorem withheldEq (T : Frames i) (B : WidthBasis i) (d : Fin 4) :
    withheldNat T B d = grossDebt (i.val+1) (discarded T B) d :=
  debtFold _ _ _

#print axioms withheldEq
