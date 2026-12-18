import Uniform2754FinalWindow
import Uniform2754FinalWeak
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

structure Short (J : Type) [Fintype J] (q : ℕ) (p : ℝ≥0∞) where
  dist : Law J
  desc : J → Key
  clean : Sm.avg dist desc (2^40+tightG.cap) ≤ 1/2/scaled
  cost : p ≤ ENNReal.ofReal (((q*Alt131.c + 20*Sm.avg dist desc (q+8)+1/2^344):ℚ):ℝ)

structure WeakCase (q : ℕ) (p : ℝ≥0∞) where
  a : Wide.SetData
  base : Clean
  w : Row
  hw : q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q
  size : 2^40+w.cap ≤ Weak.Nmax
  x : ℚ
  once : 1-x ≤ 1/2^272
  n : ℕ
  calls : n ≤ 2^41
  cost : p ≤ ENNReal.ofReal (((q*(Alt131.c + Draw2754.acceptance * Wide.mean a (2^40+w.cap))
    + earlyCharge a q w + (1-x^n)):ℚ):ℝ)

theorem WeakCase.bound {q : ℕ} {p : ℝ≥0∞} (w : WeakCase q p) (low : 1 ≤ q) :
    p ≤ ENNReal.ofReal ((3*allowanceAt q:ℚ):ℝ) :=
  w.cost.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
    (weak_total w.a w.base w.size (early_limit w.a w.base q low w.w w.hw)
      (retry_limit low w.once w.calls))))

structure Evidence (I J : Type) [Fintype I] [Fintype J] : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 → Nonempty (Short J (Q-2) (pay k))
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ p : ℚ, pay k ≤ ENNReal.ofReal (p:ℝ) ∧ Nonempty (Window I J (Q-2) p)
  weak : ∀ k, ¬strong (fail k) → usable (fail k) → Nonempty (WeakCase (Q-2) (pay k))
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))

theorem assemble {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain) (low : 3 ≤ Q)
    (e : Evidence keys fail pay Q actual I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (w.bound large fit ok)))
    · obtain ⟨s⟩ := e.short k hk (by omega)
      exact s.cost.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (short_price s.dist s.desc (Q-2) (by omega) (by omega) s.clean)))
  · intro k hk hu
    obtain ⟨w⟩ := e.weak k hk hu
    exact w.bound (by omega)

#print axioms assemble
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External
