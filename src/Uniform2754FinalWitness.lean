import Uniform2754FinalBudget
import Uniform2754FinalRetry
import Uniform2754FinalClean
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail Alt131.Bucket

namespace Final2754
open Reentry.Ledger2754 Draw2754
variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)
open Reentry Reentry.Ledger2754.ClosedHigh Contacts Batch

def shortBill (q : ℕ) (u : Key) : ℚ :=
  q*Alt131.c + 20*average u (q+8)+1/2^344

def weakBill {a : Failures} (h : usable a) (q : ℕ) (w : Row) (t : _root_.Alias29.U2754.Digest.Carry)
    (n : ℕ) :=
  q*(Alt131.c + Draw2754.acceptance * Wide.mean (Wide.data h) (2^40+w.cap))
    + earlyCharge (Wide.data h) q w + (1-(Wide.Scan2754.tries h t)^n)

structure Witness (I J : Type) [Fintype I] [Fintype J] : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 →
    ∃ u, pay k ≤ ENNReal.ofReal (shortBill (Q-2) u:ℝ)
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ p : ℚ, pay k ≤ ENNReal.ofReal (p:ℝ) ∧ Nonempty (Window I J (Q-2) p)
  weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
    ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
      2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
      pay k ≤ ENNReal.ofReal (weakBill h (Q-2) w t n:ℝ)
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))

theorem witnessed {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain) (low : 3 ≤ Q)
    (e : Witness keys fail pay Q actual I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (w.bound large fit ok)))
    · obtain ⟨u,hu⟩ := e.short k hk (by omega)
      have m := short_price oneKey (fun _ => u) (Q-2) (by omega) (by omega)
        (short_mean fit ok oneKey (fun _ => u))
      unfold Sm.avg at m
      rw [RootGame.const] at m
      exact hu.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr m))
  · intro k hk h
    obtain ⟨w,t,n,hw,size,hn,paid⟩ := e.weak k hk h
    have b : WeakCase (Q-2) (pay k) :=
      ⟨Wide.data h,clean fit ok,w,hw,size,_,Wide.Scan2754.once h t,n,hn,paid⟩
    exact b.bound (by omega)

#print axioms witnessed
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External
