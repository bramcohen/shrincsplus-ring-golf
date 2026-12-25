import Uniform2752Profile
import Uniform2752Connection
set_option autoImplicit false

/-! UNTESTED: the second half of `Uniform2753Profile` (`profile2753`), and `trees2753` of `Uniform2753Installed`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2752
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open Reentry Reentry.Ledger2754 Final2754
open Wide.Scan2754 (Input)
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Experiment

theorem profile2752 {D : Finset Query} {lower : K → ProbComp (Seed D)} {P : Fin 4 → ℚ}
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (forest : Uniform2752.Reuse.Profile g P)
    (p0 : P 0 * ((2^19-1 : ℕ) : ℚ) ≤ 1) (p1 : P 1 * ((2^23-1 : ℕ) : ℚ) ≤ 1)
    (p2 : P 2 * ((2^28-1 : ℕ) : ℚ) ≤ 1) (p3 : P 3 * ((2^34-1 : ℕ) : ℚ) ≤ 1)
    (pages : ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  via2752 keys fail coin v adv n Q amount gap actual prior g eq forest.forest p0 p1 p2 p3 pages low hi hn c loss top
#print axioms profile2752

theorem trees2752 {D : Finset Query} {lower : K → ProbComp (Seed D)} {P : Fin 4 → ℚ}
    {a : Fin 3 → ShrincsGolfCandidate.Match.Shape} {m : Fin 3 → ℕ}
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (forest : Uniform2752.Reuse.Tree.Sites g P a m)
    (p0 : P 0 * ((2^19-1 : ℕ) : ℚ) ≤ 1) (p1 : P 1 * ((2^23-1 : ℕ) : ℚ) ≤ 1)
    (p2 : P 2 * ((2^28-1 : ℕ) : ℚ) ≤ 1) (p3 : P 3 * ((2^34-1 : ℕ) : ℚ) ≤ 1)
    (pages : ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  via2752 keys fail coin v adv n Q amount gap actual prior g eq forest.forest p0 p1 p2 p3 pages low hi hn c loss top
#print axioms trees2752
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752
