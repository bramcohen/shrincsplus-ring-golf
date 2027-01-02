import Uniform2754FinalWindow
import Uniform2754FinalWeak
import Uniform2754ReplayForecast
import Uniform2754FinalRetry
import Uniform2754FinalClean
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail Alt131.Bucket
namespace Final2754
open Reentry.Ledger2754 Draw2754
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
section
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
end

section
variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)
open Reentry Reentry.Ledger2754.ClosedHigh Contacts Batch

structure Inputs (choose : Ordinary2754.Guide) (four rest deep : ℚ) : Prop where
  paired : LastSix
  retained : tableCost (Ordinary2754.keptLayers (Ordinary2754.bucketComputed choose) 26) ≤ four/10^6
  others : tableCost Ordinary2754.otherLayers ≤ rest/10^6
  high : largeBill (during deepRate) ≤ deep/10^6
  ordinaryCap : four+rest+123/1000 ≤ 4980
  deepCap : deep ≤ 2731

variable {guide : Ordinary2754.Guide} {four rest deep : ℚ}
    (inputs : Inputs guide four rest deep)
    (low : 3 ≤ Q) (e : Evidence keys fail pay Q actual I J)
include inputs in
theorem screen : ClosedHigh.Screened (four+rest+123/1000) deep :=
  ⟨through21 inputs.paired,Ordinary2754.retained26 guide inputs.retained inputs.others,inputs.high⟩

include inputs low e in
theorem two_loads (pool : four+rest+123/1000+deep ≤ 4921) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have fit := ClosedHigh.screenedFits (screen inputs) inputs.ordinaryCap inputs.deepCap
  apply assemble keys fail pay Q actual fit _ low e
  unfold Draw2754.gain
  linarith only [pool]

include inputs low e in
theorem three_loads (s : Policy.SizeBundle 19) (v : Policy.rowOK 18)
    (pool : four+rest+123/1000+deep ≤ 5119) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have fit := replayFits (direct:=1385175886/10^5) (Policy.threeOK s v) Policy.threePrice.1
    (screen inputs) inputs.ordinaryCap inputs.deepCap
  apply assemble keys fail pay Q actual fit _ low e
  linarith only [pool]

#print axioms two_loads
#print axioms three_loads
end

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
