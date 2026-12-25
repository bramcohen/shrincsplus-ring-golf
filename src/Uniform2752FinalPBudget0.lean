import Uniform2752FinalPHinge0
import Uniform2752FinalPInstance
import Uniform2752FinalPWindow2A
set_option autoImplicit false
/-! WindowBudget2 at the reference point P0 from the reference-point ledger facts `RepriceFacts` (the 2,752 ledger supplies them; the 2,754 file derived them from `Prices 2510 3089 1136 86`). The excess field is proved by the pointwise hinge domination of FinalPHinge0, valid for P.K <= 5013 only; it does not extend to the interval, where excess stays an input. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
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

/-- What the 2,754 file got from `Ledger2754.forecast` and `Draw2754.reprice`: the reference-point ledger consequences, with
the sheet numerals (`22451`, `3200`, `40000`, the cost `adj` of the regular charges, the header reserve `hr` and the
heavy cost `hv`) now parameters.  The 2,752 ledger supplies it. -/
structure RepriceFacts (S : ScanSheet) (adj hr hv : ℚ) : Prop where
  total : adj + hv + PiM S.linCap ≤ S.total
  hd : hv + PiM S.linCap ≤ S.heavyCap
  mean : Draw2754P.ratio Draw2754P.Instance.P0 * Reentry.actualGrid.sumFee Load.linearFee ≤ S.linCap/10^6
  reg : Draw2754P.ratio Draw2754P.Instance.P0 * Reentry.actualGrid.sumFee Load.directFee + hr ≤ adj/10^6
  heavy : Draw2754P.ratio Draw2754P.Instance.P0 * (Reentry.actualHeavy.pooledCost + 2/10^16) ≤ hv/10^6
  one_le : 1 ≤ Draw2754P.ratio Draw2754P.Instance.P0
  hdr : headerReserveP S Draw2754P.Instance.P0 = hr
  rate_ge : ∀ (w : Row) (r : ℚ), (w, r) ∈ AllRows.rows → 1 ≤ r

theorem budget_P0 {adj hr hv : ℚ} (Kt : ℕ)
    (hb : (Kt:ℚ)/(Alt131.K_MSG:ℚ) * (78/100) ≤ Alt131.c * 2^127) (hK : Draw2754P.Instance.P0.K ≤ Kt)
    (rep : RepriceFacts S adj hr hv) :
    Final2752P.WindowBudget2 S Draw2754P.Instance.P0 (adj - hr*10^6) S.linCap hv := by
  have hr0 : (0:ℚ) < Draw2754P.ratio Draw2754P.Instance.P0 := Draw2754P.ratio_pos Draw2754P.Instance.P0
  have hdir := sumFee_directFee_nn Reentry.actualGrid
  have hrd := mul_nonneg hr0.le hdir
  have hc : (0:ℚ) ≤ Reentry.actualHeavy.pooledCost + 2/10^16 := by
    have := pooledCost_nn Reentry.actualHeavy
    linarith
  have hB : (0:ℚ) ≤ hv := by
    have := mul_nonneg hr0.le hc
    have h := rep.heavy
    linarith
  refine
    { L_nn := ?_
      M_nn := S.linCap_nn
      B_nn := hB
      excess := excess_P0 Kt hb hK rep.reg
      mean := ?_
      heavy := ?_
      hd := rep.hd
      total := ?_
      rawMean := ?_
      rate_ge := rep.rate_ge }
  · linarith [rep.reg]
  · exact rep.mean
  · exact rep.heavy
  · rw [rep.hdr]
    linarith [rep.total]
  · nlinarith [rep.one_le, S.linCap_nn]

#print axioms budget_P0
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P
