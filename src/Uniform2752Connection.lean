import Uniform2752Forest
import Uniform2754FinalAveraged
set_option autoImplicit false

/-! UNTESTED port of `Uniform2753Connection` (`via2753`).  2,753 pins: `Uniform2753.Bridge.mixedLaws` (the seven `Laws`
rows with their key counts, from `SplitForest g` with the 2,753 `pL`), and `Uniform2754.Small.Panel.allPagesFit` with
the allowance `273258277/10^5` and pool `62378397285/10^7`.
Here: `mixedLaws2752` takes the per-class bound `P` of the 2,752 forest (`SplitForest g P`) and the seven products
`P c * K <= 1` as hypotheses (K = 2^19-1, 2^23-1, 2^28-1, 2^34-1: the `Laws` structure of `MomentKeyMass`, which is the
failure-count model and is not a price); `via2752` takes the ledger conclusion `pages` as a hypothesis in place of
`allPagesFit screened large pool`.  CAVEAT: `underAverage` itself is still stated over `Reentry.Ledger2754.Fits`;
generalising it over `Ledger2752.Sheet` is outside this family.  `Laws`' counts 110/58/3/1/121/13/6 are those of `Laws`
and are kept. -/
namespace Uniform2752.Reuse
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

variable {D : Finset Query} {K : Type} {keys : ProbComp K} {lower : K → ProbComp (Seed D)}

theorem mixedLaws2752 {P : Fin 4 → ℚ} (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (f : K → Failures) (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t)
    (w : SplitForest g P)
    (p0 : P 0 * ((2^19-1 : ℕ) : ℚ) ≤ 1) (p1 : P 1 * ((2^23-1 : ℕ) : ℚ) ≤ 1)
    (p2 : P 2 * ((2^28-1 : ℕ) : ℚ) ≤ 1) (p3 : P 3 * ((2^34-1 : ℕ) : ℚ) ≤ 1) :
    Laws keys f where
  h0 := joint_leaf prior eq w (by decide) p0 110
  h1 := joint_branch prior eq w (by decide) p1 58
  h2 := joint_suffix prior eq w (by decide) p2 3
  h3 := joint_top prior eq w (by decide) p3 1
  h4 := joint_branch prior eq w (by decide) p1 121
  h5 := joint_suffix prior eq w (by decide) p2 13
  h6 := joint_top prior eq w (by decide) p3 6

#print axioms Uniform2752.Reuse.mixedLaws2752
end
end Uniform2752.Reuse

namespace Short2755.Primary.RootGame.Alias29.External.Strong2752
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
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)

open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Experiment
theorem via2752 {D : Finset Query} {lower : K → ProbComp (Seed D)} {P : Fin 4 → ℚ}
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (forest : Uniform2752.Reuse.SplitForest g P)
    (p0 : P 0 * ((2^19-1 : ℕ) : ℚ) ≤ 1) (p1 : P 1 * ((2^23-1 : ℕ) : ℚ) ≤ 1)
    (p2 : P 2 * ((2^28-1 : ℕ) : ℚ) ≤ 1) (p3 : P 3 * ((2^34-1 : ℕ) : ℚ) ≤ 1)
    (pages : ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  obtain ⟨room,fit,ok⟩ := pages
  exact underAverage keys fail coin v adv n Q amount gap actual fit ok low hi hn
    (Uniform2752.Reuse.mixedLaws2752 prior fail g eq forest p0 p1 p2 p3) c loss top
#print axioms via2752
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752
