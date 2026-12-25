import Uniform2752LedgerCore
import Uniform2752ReplayMean
import Uniform2752FinalPRecover
import Uniform2752HeaderPAll
set_option autoImplicit false
/-! The windows of the old join become windows at `P0`. Three identifications are used: the old and
the parametric conditional draw are both equal to `Load.conditionalDraw` (`same_draw`, for any
carries), the header reading and the lifted score agree at `P0` because `ratio P0 = ratio`.
The carries of the parametric window are constant, `c0`; `old` is any carry of the original draw.
This closes the conversion hypothesis of `assemble_recovered`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Final2754
open Short2755.Primary.RootGame.Alias29.Draw2752P (WindowSheet)
open CellChoice.Build.KeyTail Alt131.Bucket
open Reentry.Ledger2752 Draw2754
open Reentry Reentry.Ledger2752.ClosedHigh
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open Draw2754P.Instance (P0)

theorem draw_inst (old : _root_.Alias29.Digest.Carry) (m : Mask (Fin 512))
    (c : _root_.Alias29.U2754.DigestP.Carry P0) (t : _root_.Alias29.U2754.Digest.Carry) :
    Draw2754P.conditionalDraw P0 m c = Draw2754.conditionalDraw m t :=
  (Draw2754P.same_draw P0 m c old).trans (Draw2754.same_draw m t old).symm

theorem header_inst : Draw2754P.header P0 = Draw2754.header := by
  funext k n H
  unfold Draw2754P.header Draw2754.header
  rw [Draw2754P.Instance.ratio_inst]

theorem readHeader_inst (m : Mask (Fin 512)) :
    Draw2754P.readHeader P0 m = Draw2754.readHeader m := by
  funext j c H
  unfold Draw2754P.readHeader Draw2754.readHeader
  rw [header_inst]

theorem liftScore_inst {I J : Type} [Fintype I] [Fintype J] (x : J → I → ℚ) :
    Draw2754P.liftScore x P0 = Draw2754.liftScore x := by
  funext j i
  simp only [Draw2754P.liftScore, Draw2754.liftScore, Draw2754P.Instance.ratio_inst]

def windowP_of {I K : Type} [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (old : _root_.Alias29.Digest.Carry) (c0 : _root_.Alias29.U2754.DigestP.Carry P0)
    (w : Draw2754.Window I K q p) : Final2752P.Window P0 I K q p :=
  { trial := w.trial, row := w.row, rate := w.rate, entry := w.entry, edge := w.edge
    x := w.x, nn := w.nn, ν := w.ν, m := w.m, carry := fun _ => c0
    ordinary := by
      have hk (k : K) := draw_inst old (w.m k) c0 (w.carry k)
      simp only [Draw2754P.replay, hk]
      exact w.ordinary
    y := w.y
    large := by
      have hk (k : K) := draw_inst old (w.m k) c0 (w.carry k)
      intro j
      simp only [hk]
      exact w.large j
    e := w.e
    hdr := by
      have hk (k : K) := draw_inst old (w.m k) c0 (w.carry k)
      intro j
      simp only [hk, readHeader_inst]
      exact w.hdr j
    point := by
      intro i
      simp only [liftScore_inst]
      exact w.point i
    early := w.early
    pay := w.pay }

#print axioms windowP_of
variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

/-- The conclusion of `Final2754.assemble` from the parametric layer at `P0`, with no conversion
hypothesis left; `old` and `c0` are carries of the two draws. -/
theorem assemble_recovered_all {S : ScanSheet} {adj hr hv : ℚ} (F : P0Facts)
    (hlo : S.Klo ≤ Draw2754P.Instance.P0.K) (hhi : Draw2754P.Instance.P0.K ≤ S.Khi)
    (Kt : ℕ) (hb : (Kt:ℚ)/(Alt131.K_MSG:ℚ) * (78/100) ≤ Alt131.c * 2^127)
    (hKt : Draw2754P.Instance.P0.K ≤ Kt) (rep : RepriceFacts S adj hr hv) (W : WindowSheet) (link : WindowLink S P0 W) (old : _root_.Alias29.Digest.Carry)
    (c0 : _root_.Alias29.U2754.DigestP.Carry P0)
    (low : 3 ≤ Q)
    (e : Final2754.Evidence keys fail pay Q actual I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  assemble_recovered keys fail pay Q actual (fun {_ _} w => windowP_of old c0 w) F hlo hhi Kt hb hKt rep W link low e

#print axioms assemble_recovered_all
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P