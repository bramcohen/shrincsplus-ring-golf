import Uniform2754ChainWarmProofTraceLagHornerDebtLate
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

private theorem cutRange (n m : ℕ) (h : m ≤ n) (f : ℕ → ℕ) :
    ∑ a ∈ range m,f a = ∑ a ∈ range n,if a < m then f a else 0 := by
  rw [←sum_filter,show (range n).filter (fun a => a < m) = range m by
    ext a; simp only [mem_filter,mem_range]; omega]

theorem narrowPanel {q k j b : ℕ} (d : Fin 4) (m v : Mask) (hk : k+b ≤ q) (hj : j ≤ k) :
    ∑ c ∈ range (j+b+1),backMax v j b c * debtTotal q d k j b c m v =
    ∑ x ∈ compactList q k,claimed q d k j b m v x := by
  rw [latePanel,compactList,sum_filter,sum_product]
  rw [cutRange (k+1) (k-j+1) (by omega)]
  apply sum_congr rfl
  intro s _
  rw [sum_product]
  split
  · rename_i hs
    rw [cutRange (q-k+1) (q-(k+b)+1) (by omega)]
    apply sum_congr rfl
    intro p _
    split
    · rename_i hp
      apply sum_congr rfl
      intro y _
      simp only [claimed,if_pos (show k+b+p ≤ q ∧ s+j ≤ k by omega)]
      split
      · exact rfl
      rename_i hy
      have hu := Send.Shared.unused q d (k,Send.Sleep.capAt q (j+b),m,v) (s,p,y)
        (show p+s < y by omega)
      change menuAt q d ((k,Send.Sleep.capAt q (j+b),m,v),s,p,y) = 0 at hu
      rw [menuNumEq] at hu
      have hz := Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hu).resolve_right
        (mul_pos (factorOk q 0) (factorOk q s)).ne')
      simp [panelFee,panelMask,hz]
    simp [claimed,show ¬k+b+p ≤ q by omega]
  simp [claimed,show ¬s+j ≤ k by omega]

def deferred (q : ℕ) (W : ℕ → ℕ) (d : Fin 4) :=
  ∑ k ∈ range (q+1), ∑ x ∈ choices q d k, ∑ j ∈ range (k+1), ∑ b ∈ range (q-k+1),
    if b < 26 then firstDebt q W x.1 k j * payout (q-k) 2 b *
      claimed q d k j b x.1 x.2.1 x.2.2 else 0

theorem deferEq (q : ℕ) (W : ℕ → ℕ) (d : Fin 4) :
    grossDebt q W d = deferred q W d := by
  unfold grossDebt deferred choices
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [sum_product]
  apply sum_congr rfl
  intro m _
  simp only [lateTotal,mul_sum]
  rw [sum_comm,sum_product]
  apply sum_congr rfl
  intro v _
  rw [sum_comm (s:=compactList q k)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [sum_comm (s:=compactList q k)]
  apply sum_congr rfl
  intro b hb
  rw [mem_range] at hb
  by_cases h : b < 26
  · simp only [if_pos h,narrowPanel d m v (show k+b ≤ q by omega) (show j ≤ k by omega),
      mul_sum,mul_assoc]
  simp [h]

#print axioms narrowPanel
#print axioms deferEq
