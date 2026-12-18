import Uniform2754ChainWarmProofTraceLagHornerDebtContract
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

theorem deadCell (q : ℕ) (d : Fin 4) (k j b c : ℕ) (m v : Mask)
    (s p y : ℕ) (hy : p+s < y) : debtCell q d k j b c m v s p y = 0 := by
  let a : Item := ((k,Send.Sleep.capAt q (j+b),m,v),s,p,y)
  have hu : menuAt q d a = 0 := Send.Shared.unused q d a.1 a.2 hy
  rw [menuNumEq] at hu
  have hp := mul_pos (factorOk q 0) (factorOk q a.2.1)
  have hz : menuNat q d a = 0 := Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hu).resolve_right hp.ne')
  unfold a at hz
  simp [debtCell,hz]

def panelMask (q : ℕ) (m v : Mask) (k j b : ℕ) (x : Send.Shared.Index) : Item :=
  ((k,Send.Sleep.capAt q (j+b),m,v),x)

def debtWeight (q : ℕ) (v : Mask) (k j b : ℕ) (x : Send.Shared.Index) :=
  (k-j).descFactorial x.1 * payout (q-(k+b)) 3 x.2.1 *
    ∑ c ∈ range (j+b+1),backMax v j b c * hot q x (min 6 c)

theorem latePanel (q : ℕ) (d : Fin 4) (k j b : ℕ) (m v : Mask) :
    ∑ c ∈ range (j+b+1),backMax v j b c * debtTotal q d k j b c m v =
    ∑ s ∈ range (k-j+1), ∑ p ∈ range (q-(k+b)+1), ∑ y ∈ range (q+1),
      panelFee q d (panelMask q m v k j b (s,p,y)) * debtWeight q v k j b (s,p,y) := by
  simp only [debtTotal,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [panelFee,panelMask,debtWeight,debtCell,mul_sum]
  apply sum_congr rfl
  intro c _
  ring

def claimed (q : ℕ) (d : Fin 4) (k j b : ℕ) (m v : Mask) (x : Send.Shared.Index) :=
  if k+b+x.2.1 ≤ q ∧ x.1+j ≤ k then
    panelFee q d (panelMask q m v k j b x) * debtWeight q v k j b x
  else 0
