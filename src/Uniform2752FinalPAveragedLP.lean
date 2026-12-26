import Uniform2752FinalPLedgerP
import Uniform2752FinalPAveraged
import Uniform2752FinalPScheduleLP
import Uniform2752FinalPPostedGame
import Uniform2754FinalAveraged

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPAveraged` (on main); changes: the argument `L : External.Ledger actualLaw largeLaw a d` becomes `L : External.LedgerP actualLaw largeLaw a d` (`LedgerP`: the fields of
`External.Ledger` without `reg`; `Uniform2752FinalPLedgerP`), and the declarations are renamed `underAverage`→`underAverageLP`. Statements and proofs are otherwise those of the landed file (they use only
`L.mean`, `L.hc`, `L.hd`, `L.nx`, `L.ny`, `L.localPrice`). Joint satisfiability: as the landed statement; `External.Ledger.toP` gives a `LedgerP` from any `External.Ledger`.
-/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
open Final2754P.Interval
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)
theorem underAverageLP {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H) (hK : InScanH H P)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL)
    (total : aL+dL ≤ cap) (hd : dL ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ aL/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dL/10^6)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (hF : ∀ {M : Type} [Fintype M] [DecidableEq M] (v : Spec P) (a : Adv Salt M Answer) (z : Row),
      z ∈ tightTable → HeaderForecast P oneKey (fun _ => v) (fun _ => a) (Q-2) z R)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (law : Laws keys fail) (c : Comparison P fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  let p := fun k => amount k - gap k
  have b' : expectedValue keys amount ≤ expectedValue keys p +
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
    refine le_trans ?_ (add_le_add le_rfl loss)
    rw [←expectedValue_add]
    exact expectedValue_mono keys (fun _ => tsub_le_iff_right.mp le_rfl)
  obtain ⟨N,w,hw,m⟩ := strongScheduleLP P hE hK cap heavy lin R hv R0 L total hd mean regular high F (Q-2) hF
    (by omega) hi
  obtain ⟨z,r⟩ := weakScheduleLP P hE hS hK L F (Q-2) (by omega) hi
  apply mixed_horizon keys fail p Q low law _ _ _ actual
    (top.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b' bot_le)))
  · intro k h
    refine (tsub_le_iff_right.mpr (c.main N hw w k h)).trans
      (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    exact (RootGame.mono (coin k)
      (fun i => m (postedMasked P (v k i) (fail k) h) (adv k i))).trans_eq
      (RootGame.const _ _)
  · intro k s h
    refine (tsub_le_iff_right.mpr (c.rare z k s h)).trans
      (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    exact (RootGame.mono (coin k) (fun i => r h (v k i) (adv k i) (n k i) (hn k i))).trans_eq
      (RootGame.const _ _)
  · intro k h
    exact tsub_le_self.trans (c.other k h)

#print axioms underAverageLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
