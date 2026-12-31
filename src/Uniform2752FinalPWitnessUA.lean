import Uniform2752FinalPLedgerP
import Uniform2752FinalPAveraged
import Uniform2752FinalPScheduleLP
import Alias29ColumnStopped
import Uniform2752FinalPWindow
import Uniform2752FinalPMarks
import Uniform2752FinalPAverage
import Uniform2752FinalPMeanCap
import Uniform2752FinalPInterval
import Uniform2754FinalPStrong
import Alias29ExternalLedger
import Uniform2752FinalPRowTape
import Uniform2754FinalPReplay
import Uniform2754FinalPLocal
import Uniform2752FinalPWitnessPinned
import Uniform2752FinalPWitnessFromComparisonLP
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
structure WitnessPinnedUA {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ)
  (actual : ℝ≥0∞) (P : _root_.Alias29.U2754.DigestP.Point) : Prop where
 law : Laws keys fail
 short : ∀ k, strong (fail k) → Q-2 < 380688 → pay k ≤ ENNReal.ofReal (allowanceAt (Q-2):ℝ)
 window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : ℚ), pay k ≤ ENNReal.ofReal (p:ℝ) ∧
    ∃ w : Draw2754P.Window P Whole I J (Q-2) p, Pinned w
 weak : ∀ k, ¬strong (fail k) → usable (fail k) → pay k ≤ ENNReal.ofReal ((3*allowanceAt (Q-2):ℚ):ℝ)
 unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
 bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
   (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
theorem shortQuoteLP (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P)
  {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL) {d B : ℚ} (F : Final2754P.ShortWeak P d B)
  (q : ℕ) (lo : 1 ≤ q) (small : ¬ 380688 ≤ q)
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] (v : Spec P) (a : Adv Salt Msg Answer) :
  quote q v.game a q Sm.w ≤ allowanceAt q := by
 have m := Final2754P.short_price P F oneKey (fun _ => v.key) q lo (by omega)
  (Strong2754P.short_meanLP hE P hK L oneKey (fun _ => v.key))
 unfold Sm.avg at m
 rw [RootGame.const] at m
 exact (postedShortRaw P F v a q (by omega)).trans m
theorem shortField_of_comparison (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H)
  (hK : InScanH H P) {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL) {d B : ℚ}
  (F : Final2754P.ShortWeak P d B)
  {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
  (fail : K → Failures) (coin : K → Law C)
  (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
  (Q : ℕ) (amount gap : K → ℝ≥0∞)
  (c : Comparison P fail coin v adv n Q amount gap) (low : 3 ≤ Q) :
  ∀ k, strong (fail k) → Q-2 < 380688 →
    amount k - gap k ≤ ENNReal.ofReal (allowanceAt (Q-2):ℝ) := by
 intro k h small
 refine (tsub_le_iff_right.mpr (c.main (Q-2) (.inr ⟨rfl, by omega⟩) Sm.w k h)).trans
  (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
 exact (RootGame.mono (coin k)
  (fun i => shortQuoteLP P hE hK L F (Q-2) (by omega) (by omega) (postedMasked P (v k i) (fail k) h)
    (adv k i))).trans_eq (RootGame.const _ _)
theorem weakField_of_comparison (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H)
  (hS : EndSmaller H) (hK : InScanH H P) {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL)
  {d B : ℚ} (F : Final2754P.ShortWeak P d B)
  {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
  (fail : K → Failures) (coin : K → Law C)
  (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
  (Q : ℕ) (amount gap : K → ℝ≥0∞)
  (c : Comparison P fail coin v adv n Q amount gap) (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
  (hn : ∀ k i, n k i ≤ 2^41) :
  ∀ k, ¬strong (fail k) → usable (fail k) →
    amount k - gap k ≤ ENNReal.ofReal ((3*allowanceAt (Q-2):ℚ):ℝ) := by
 obtain ⟨z,r⟩ := weakScheduleLP P hE hS hK L F (Q-2) (by omega) hi
 intro k s h
 refine (tsub_le_iff_right.mpr (c.rare z k s h)).trans
  (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
 exact (RootGame.mono (coin k) (fun i => r h (v k i) (adv k i) (n k i) (hn k i))).trans_eq
  (RootGame.const _ _)
theorem witnessPinnedUA_of_comparison (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H)
  (hS : EndSmaller H) (hK : InScanH H P) {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL)
  {d B : ℚ} (F : Final2754P.ShortWeak P d B)
  {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
  (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
  (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
  (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)
  (c : Comparison P fail coin v adv n Q amount gap) (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
  (hn : ∀ k i, n k i ≤ 2^41) (law : Laws keys fail)
  (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
  (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
    expectedValue keys amount) :
  WitnessPinnedUA keys fail (fun k => amount k - gap k) Q actual P :=
 ⟨law, shortField_of_comparison P hE hK L F fail coin v adv n Q amount gap c low,
   windowField_of_comparisonLP P fail coin v adv n Q amount gap hE hK L c hi,
   weakField_of_comparison P hE hS hK L F fail coin v adv n Q amount gap c low hi hn,
   unit_of_comparison P fail coin v adv n Q amount gap c,
   bridge_of_top (keys := keys) (actual := actual) (Q := Q) (amount := amount) (gap := gap) loss top⟩
#print axioms shortQuoteLP
#print axioms shortField_of_comparison
#print axioms weakField_of_comparison
#print axioms witnessPinnedUA_of_comparison
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
