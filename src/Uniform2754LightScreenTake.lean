import Uniform2754LightChargedMono
import Alias29ColumnLocalAvg

/-! UNTESTED. `Local.assess` with a smaller target: any amount below the weighted wins net of the retry term still has a stopped comparison, with the same auxiliary data,
`LocalTest`, `Fixed`, permitted length, row and opponent evidence as `Local.assess`. No new premise; the amount is only lowered. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (sk : SecretKey)
open Stopped Windows RateAudit Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey) (g : Game Answer)
variable (dec : BitVec 256 → Option Answer)
variable (row : Row)

namespace Local

/-- UNTESTED. The comparison of `assess` at any smaller amount. -/
theorem assess_le (law : 𝒮[accDist (config g)] = 𝒮[decodeLaw dec]) (perm : permitted (Q-2) L)
    (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)
    (aux : View → ℝ≥0∞) (small : ∀ c, aux c ≤ 1)
    (fixed : ∀ b e : List Answer, b.length = L → e.length = row.cap →
      Fixed g (opponent w a pk s).player (Q-2) L (observedCore aux) b e)
    (retry : Starts → DigTab → ℝ≥0∞)
    (factor : ∀ r ∈ support (saltSupply g), ∀ T ∈ support (ST dec),
      credit r T ≤ 1 ∧ (retry r T = 1 ∨ LocalTest w sk a Q L s pk g G credit aux r T))
    {y : ℝ≥0∞} (hy : y ≤ takeEV g dec (wonAt w sk a Q G credit) - takeEV g dec retry) :
    Comparison g (opponent w a pk s).player (Q-2) L row y :=
  Short2755.Primary.RootGame.Alias29.External.Stopped.comparison_mono (Q-2) g _ L row hy
    (assess w sk a Q L s pk g dec row law perm G credit aux small fixed retry factor)

#print axioms assess_le
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
