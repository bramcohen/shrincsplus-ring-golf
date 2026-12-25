import Uniform2752LedgerCore
import Uniform2752ReplayMean
import Uniform2754FinalJoin
import Uniform2752FinalPWeak
import Uniform2752FinalPWindow3
set_option autoImplicit false
/-! Parametric twins of `Short`, `WeakCase`, `Evidence` and `assemble` of `Uniform2754FinalJoin`.
The scan point `P` enters through `ShortWeak P d B` (short and weak prices), the window budget
`WindowBudget2 S P L M B'` (windows) and the scan hypothesis `InScan S P`. The ledger pair `fit`, `ok` is
not used. -/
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

structure ShortP (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) (J : Type) [Fintype J]
    (q : ℕ) (p : ℝ≥0∞) where
  dist : Law J
  desc : J → Key
  clean : Sm.avg dist desc (2^40+tightG.cap) ≤ 1/2/Final2754P.scaled P
  cost : p ≤ ENNReal.ofReal (((q*Alt131.c + (d+16)*Sm.avg dist desc (q+8)+1/2^344):ℚ):ℝ)

structure WeakCaseP (P : _root_.Alias29.U2754.DigestP.Point) (q : ℕ) (p : ℝ≥0∞) where
  a : Wide.SetData
  base : Final2754P.Clean P
  w : Row
  hw : q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q
  size : 2^40+w.cap ≤ Weak.Nmax
  x : ℚ
  once : 1-x ≤ 1/2^272
  n : ℕ
  calls : n ≤ 2^41
  cost : p ≤ ENNReal.ofReal (((q*(Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * Wide.mean a (2^40+w.cap))
    + earlyCharge a q w + (1-x^n)):ℚ):ℝ)

theorem WeakCaseP.bound (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) {d B : ℚ}
    (F : ShortWeak P d B) (W : WindowSheet) (link : WindowLink S P W) {q : ℕ} {p : ℝ≥0∞} (w : WeakCaseP P q p) (low : 1 ≤ q) :
    p ≤ ENNReal.ofReal ((3*W.allowance q:ℚ):ℝ) := by
  rw [← link.allow_eq q]
  exact w.cost.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
    (Final2754P.weak_total P F w.a w.base w.size (Final2752P.early_limit P hK w.a w.base q low w.w w.hw)
      (Final2754.retry_limit low w.once w.calls))))

variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

structure EvidenceP (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) (I J : Type) [Fintype I]
    [Fintype J] : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 → Nonempty (ShortP P d J (Q-2) (pay k))
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ p : ℚ, pay k ≤ ENNReal.ofReal (p:ℝ) ∧ Nonempty (Window P I J (Q-2) p)
  weak : ∀ k, ¬strong (fail k) → usable (fail k) → Nonempty (WeakCaseP P (Q-2) (pay k))
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))

theorem assembleP (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) {d B L M B' : ℚ}
    (F : ShortWeak P d B) (b : WindowBudget2 S P L M B') (W : WindowSheet) (link : WindowLink S P W) (low : 3 ≤ Q)
    (e : EvidenceP keys fail pay Q actual P d I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (by rw [link.allow_eq]; exact Window.boundP P hK b W link w large)))
    · obtain ⟨s⟩ := e.short k hk (by omega)
      exact s.cost.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Final2754P.short_price P F s.dist s.desc (Q-2) (by omega) (by omega) s.clean)))
  · intro k hk hu
    obtain ⟨w⟩ := e.weak k hk hu
    exact (by rw [link.allow_eq]; exact w.bound P hK F W link (by omega))

#print axioms assembleP
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P