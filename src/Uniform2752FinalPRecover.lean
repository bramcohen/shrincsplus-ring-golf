import Uniform2752LedgerCore
import Uniform2752ReplayMean
import Uniform2752FinalPJoin
import Uniform2752FinalPInstance
import Uniform2752FinalPBudget0
set_option autoImplicit false
/-! The parametric layer at the reference point `P0` gives back the old join: the old `Short`,
`WeakCase` and `Evidence` of `Uniform2754FinalJoin` become their `P0` twins, and `assembleP` at
`P0` (with `shortWeak_P0`, `budget_P0` and the scan interval at `P0`) concludes what the old
`assemble` concludes. The old windows enter through one conversion hypothesis `conv`, the
identification of the old and parametric draw at `P0` for a window; it is the only part not proved
here. -/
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
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open Draw2754P.Instance (P0 acceptance_inst)

/-- The reference point lies in the scan interval of the sheet (the 2,754 file unfolded `Klo = 4379`, `Khi = 5713`
against `P0.K = 4379`; here the two inequalities are hypotheses). -/
theorem inScan_P0 (S : ScanSheet) (hlo : S.Klo ≤ Draw2754P.Instance.P0.K)
    (hhi : Draw2754P.Instance.P0.K ≤ S.Khi) : Final2752P.InScan S P0 :=
  ⟨hlo, hhi⟩

def shortP_of_short {J : Type} [Fintype J] {q : ℕ} {p : ℝ≥0∞} (s : Final2754.Short J q p) :
    Final2752P.ShortP P0 4 J q p := by
  refine ⟨s.dist, s.desc, ?_, ?_⟩
  · rw [scaled_inst]
    exact s.clean
  · have e : ((4:ℚ)+16) = 20 := by norm_num
    rw [e]
    exact s.cost

def weakCaseP_of_weak {q : ℕ} {p : ℝ≥0∞} (w : Final2754.WeakCase q p) :
    Final2752P.WeakCaseP P0 q p := by
  refine ⟨w.a, clean_inst w.base, w.w, w.hw, w.size, w.x, w.once, w.n, w.calls, ?_⟩
  rw [acceptance_inst]
  exact w.cost

variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem evidenceP_of_evidence
    (conv : ∀ {q : ℕ} {p : ℚ},
      _root_.Short2755.Primary.RootGame.Alias29.Draw2754.Window I J q p →
        Final2752P.Window P0 I J q p)
    (e : Final2754.Evidence keys fail pay Q actual I J) :
    Final2752P.EvidenceP keys fail pay Q actual P0 4 I J :=
  { law := e.law
    short := fun k hk lt => (e.short k hk lt).map shortP_of_short
    window := fun k hk big => by
      obtain ⟨p, hp, ⟨w⟩⟩ := e.window k hk big
      exact ⟨p, hp, ⟨conv w⟩⟩
    weak := fun k hk hu => (e.weak k hk hu).map weakCaseP_of_weak
    unit := e.unit
    bridge := e.bridge }

/-- The conclusion of `Final2754.assemble`, from the parametric layer at `P0`. -/
theorem assemble_recovered
    (conv : ∀ {q : ℕ} {p : ℚ},
      _root_.Short2755.Primary.RootGame.Alias29.Draw2754.Window I J q p →
        Final2752P.Window P0 I J q p)
    {adj hr hv : ℚ} (F : P0Facts) (hlo : S.Klo ≤ Draw2754P.Instance.P0.K)
    (hhi : Draw2754P.Instance.P0.K ≤ S.Khi) (Kt : ℕ) (hb : (Kt:ℚ)/(Alt131.K_MSG:ℚ) * (78/100) ≤ Alt131.c * 2^127)
    (hKt : Draw2754P.Instance.P0.K ≤ Kt)
    (rep : RepriceFacts S adj hr hv) (W : WindowSheet) (link : WindowLink S Draw2754P.Instance.P0 W) (low : 3 ≤ Q)
    (e : Final2754.Evidence keys fail pay Q actual I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  Final2752P.assembleP keys fail pay Q actual P0 (inScan_P0 S hlo hhi) (shortWeak_P0 F) (budget_P0 Kt hb hKt rep) W link low
    (evidenceP_of_evidence keys fail pay Q actual conv e)

#print axioms assemble_recovered
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P