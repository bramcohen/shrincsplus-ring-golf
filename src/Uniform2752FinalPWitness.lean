import Uniform2752LedgerCore
import Uniform2752ReplayMean
import Uniform2752FinalPJoin
import Uniform2754FinalWitness
set_option autoImplicit false
/-! Parametric twins of `shortBill`, `weakBill`, `Witness` and `witnessed` of
`Uniform2754FinalWitness`. The pair `fit`, `ok` is replaced by `RawAux` and the scan hypothesis. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Final2754
open CellChoice.Build.KeyTail Alt131.Bucket
open Reentry.Ledger2752 Draw2754
open Reentry Reentry.Ledger2752.ClosedHigh
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def shortBillP (d : ℚ) (q : ℕ) (u : Key) : ℚ :=
  q*Alt131.c + (d+16)*average u (q+8)+1/2^344

def weakBillP (P : _root_.Alias29.U2754.DigestP.Point) {a : Failures} (h : usable a) (q : ℕ)
    (w : Row) (t : _root_.Alias29.U2754.Digest.Carry) (n : ℕ) :=
  q*(Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * Wide.mean (Wide.data h) (2^40+w.cap))
    + earlyCharge (Wide.data h) q w + (1-(Wide.Scan2754.tries h t)^n)

variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

structure WitnessP (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) (I J : Type) [Fintype I]
    [Fintype J] : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 →
    ∃ u, pay k ≤ ENNReal.ofReal (shortBillP d (Q-2) u:ℝ)
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ p : ℚ, pay k ≤ ENNReal.ofReal (p:ℝ) ∧ Nonempty (Window P I J (Q-2) p)
  weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
    ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
      2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
      pay k ≤ ENNReal.ofReal (weakBillP P h (Q-2) w t n:ℝ)
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))

theorem witnessedP (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) (raw : RawAux S)
    {d B L M B' : ℚ} (F : ShortWeak P d B) (b : WindowBudget2 S P L M B') (W : WindowSheet) (link : WindowLink S P W) (low : 3 ≤ Q)
    (e : WitnessP keys fail pay Q actual P d I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (by rw [link.allow_eq]; exact Window.boundP P hK b W link w large)))
    · obtain ⟨u,hu⟩ := e.short k hk (by omega)
      have m := Final2754P.short_price P F oneKey (fun _ => u) (Q-2) (by omega) (by omega)
        (Final2752P.short_mean P hK raw oneKey (fun _ => u))
      unfold Sm.avg at m
      rw [RootGame.const] at m
      exact hu.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr m))
  · intro k hk h
    obtain ⟨w,t,n,hw,size,hn,paid⟩ := e.weak k hk h
    have b : WeakCaseP P (Q-2) (pay k) :=
      ⟨Wide.data h,Final2752P.clean P hK raw,w,hw,size,_,Wide.Scan2754.once h t,n,hn,paid⟩
    exact (by rw [link.allow_eq]; exact b.bound P hK F W link (by omega))

#print axioms witnessedP
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P