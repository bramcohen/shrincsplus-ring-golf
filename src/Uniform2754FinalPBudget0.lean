import Uniform2754FinalPHinge0
import Uniform2754FinalPInstance
import Uniform2754FinalPWindow2A
import Uniform2754HeaderLedger
/-! WindowBudget2 at the reference point P0 from the old ledger. Conditional on the same hypothesis Prices 2510 3089 1136 86 as Ledger2754.forecast. The excess field is proved by the pointwise hinge domination of FinalPHinge0, valid for P.K <= 5013 only; it does not extend to the interval, where excess stays an input. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch
open _root_.Alias29.U2754.Digest (Place)
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
open Reentry
open Final2754
open _root_.Short2755.Primary.Grid.Join.Measure

/-- The grid sum of the direct fee is nonnegative. -/
theorem sumFee_directFee_nn {B : Type} [Fintype B] (g : Load.Grid B) :
    0 ≤ g.sumFee Load.directFee := by
  have h := sumFee_mono g (φ := fun _ => (0:ℚ)) (ψ := Load.directFee) (fun p => Load.directNN p)
  have h0 : g.sumFee (fun _ => (0:ℚ)) = 0 := by simp [Load.Grid.sumFee]
  rw [h0] at h
  exact h

/-- The pooled heavy cost of any charge table is nonnegative. -/
theorem pooledCost_nn (c : Load.Charges) : 0 ≤ c.pooledCost := by
  unfold Load.Charges.pooledCost Load.unscaled
  refine sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => mul_nonneg ?_ (c.nn _ _))
  unfold Load.common
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- The heavy cost from the two large-bill prices, the scaled tail bound and the core split. -/
theorem heavyCost_le (hp : Reentry.Ledger2754.Prices 2510 3089 1136 86) :
    Reentry.Ledger2754.heavyCost ≤
      1323 + Reentry.Uniform2754.dust + Reentry.Uniform2754.pad := by
  obtain ⟨-, -, d, b⟩ := hp
  have t := Reentry.Tail2754.scaled
  rw [Reentry.coreSplit] at t
  unfold Reentry.Ledger2754.charge Reentry.Uniform2754.scale at d b
  unfold Reentry.Ledger2754.heavyCost Reentry.Ledger2754.charge Reentry.Uniform2754.dust
    Reentry.Uniform2754.scale
  linarith only [t, d, b]

theorem cap_scaled_pos : (97/100 : ℚ) ≤ Alt131.c * 2^127 := by
  first
    | decide +kernel
    | norm_num [Alt131.c, Alt131.A]

/-- The bracket of the mean cap at `M = 40000`. -/
theorem PiM_40000_le : PiM 40000 ≤ 825 := by
  have hX := cap_scaled_pos
  have hpos : (0:ℚ) < 2*(Alt131.c*2^127)*10^6 := by linarith
  unfold PiM
  rw [div_le_iff₀ hpos]
  first
    | linarith
    | nlinarith [hX]

theorem headerReserveP_P0 :
    headerReserveP Draw2754P.Instance.P0 = Draw2754.headerReserve := by
  unfold headerReserveP Draw2754.headerReserve
  rw [Draw2754P.Instance.K_inst]
  norm_num

theorem budget_P0 (hp : Reentry.Ledger2754.Prices 2510 3089 1136 86) :
    Final2754P.WindowBudget2 Draw2754P.Instance.P0
      (Draw2754.adjustedRegular - Draw2754.headerReserve*10^6) 40000
      Reentry.Ledger2754.heavyCost := by
  have hf := Reentry.Ledger2754.forecast hp
  obtain ⟨pool, hd0, mean, reg, high⟩ := Draw2754.reprice hf
  have hr : (0:ℚ) < Draw2754.ratio := Draw2754.ratio_pos
  have hdir := sumFee_directFee_nn Reentry.actualGrid
  have hPi := PiM_40000_le
  have hH := heavyCost_le hp
  have hsc : (1:ℚ) ≤ Draw2754.ratio := by
    unfold Draw2754.ratio Reentry.Uniform2754.scale
    norm_num
  have hB : (0:ℚ) ≤ Reentry.Ledger2754.heavyCost := by
    have hs : (0:ℚ) ≤ Reentry.Uniform2754.scale := by
      unfold Reentry.Uniform2754.scale; norm_num
    have hpad : (0:ℚ) ≤ Reentry.Uniform2754.pad := by
      unfold Reentry.Uniform2754.pad; norm_num
    have hc : (0:ℚ) ≤ Reentry.actualHeavy.pooledCost + 2/10^16 := by
      have := pooledCost_nn Reentry.actualHeavy
      linarith
    have := mul_nonneg hs (mul_nonneg hc (by norm_num : (0:ℚ) ≤ 10^6))
    unfold Reentry.Ledger2754.heavyCost Reentry.Ledger2754.charge
    linarith
  have hrd := mul_nonneg hr.le hdir
  refine
    { L_nn := ?_
      M_nn := by norm_num
      B_nn := hB
      excess := excess_P0 hf
      mean := ?_
      heavy := ?_
      hd := ?_
      total := ?_
      rawMean := ?_ }
  · linarith
  · rw [Draw2754P.Instance.ratio_inst]; exact mean
  · rw [Draw2754P.Instance.ratio_inst]; exact high
  · have : Reentry.Uniform2754.dust + Reentry.Uniform2754.pad ≤ 1 := by
      unfold Reentry.Uniform2754.dust Reentry.Uniform2754.pad Reentry.Uniform2754.scale
      norm_num
    linarith
  · rw [headerReserveP_P0]
    unfold Draw2754.cap Draw2754.gain at pool
    have e : Draw2754.adjustedRegular - Draw2754.headerReserve*10^6 +
        Draw2754.headerReserve*10^6 = Draw2754.adjustedRegular := by ring
    linarith
  · rw [Draw2754P.Instance.ratio_inst]
    linarith

#print axioms budget_P0
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P
