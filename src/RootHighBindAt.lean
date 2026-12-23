import RootHighBind
import RootPrefixActualAt
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount sharedScan observe goodDigest goodGives Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

/-! UNTESTED. The charged inputs of `RootHighBind` (`highScore`, `weightedHigh`, `charge`, `nonneg`) at tape
length `T` on `IndexAt T`. They do not depend on the key law, so they serve `Counter92.sharedAt ... n` (key
`keyAt n`) at `T = n+1` unchanged. At `T = 2^26` they are the originals. -/

variable {K Msg : Type} [Fintype K] [DecidableEq Msg]
    (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest) (T : ℕ)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))
local notation "J" => IndexAt a F o w q oth adv T

/-- UNTESTED. `highScore` at tape length `T`. -/
def highScoreT (f : K → P → List Choice → ℚ) (i : J) : ℚ :=
  HighTail.weighted (a i.1) (f i.1)
    (fun p => Counter92.atPosition ((D) i.1) (Counter92.decode (F i.1)) p
      T ((A) i.1) (oth i.1) (adv i.1) q (2^40) w.cap) i.2

/-- UNTESTED. `weightedHigh` at tape length `T`. -/
def weightedHighT := highScoreT a F o w q oth adv T (fun _ p => HighTail.excess (cls p))

/-- UNTESTED. `charge` at tape length `T`. -/
def chargeT (fire : J → ℚ) (i : J) :=
  acc * weightedHighT a F o w q oth adv T i + fire i

/-- UNTESTED. `nonneg` at tape length `T`. -/
theorem nonnegT (fire : J → ℚ) (nn : ∀ i, 0 ≤ fire i) (i : J) :
    0 ≤ chargeT a F o w q oth adv T fire i := by
  apply add_nonneg _ (nn i)
  apply mul_nonneg (show 0 ≤ acc by decide +kernel)
  exact sum_nonneg fun p _ => mul_nonneg ((draw (a i.1)).pos p) (HighTail.positive _ _)

#print axioms nonnegT
end
end Short2755.Primary.RootGame.CellChoice.Build
