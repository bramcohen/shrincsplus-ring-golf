import RootFundPrior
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

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical


/-! UNTESTED. `atKey` and `mixed` with the tape length `T` of `Counter92.params` as a parameter. The adversary
type `Adv Salt Msg Digest` does not depend on `T`, so the same adversary is used; at `T = 2^26` both are the
originals by `rfl`. -/

variable {K Msg : Type} [DecidableEq Msg] (keys : ProbComp K)
  (F : K → Frozen) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest) (T : ℕ)

/-- UNTESTED. `atKey` at tape length `T`. -/
def atKeyAt (k : K) : ℝ≥0∞ :=
  if h : KeyPrior.good F k then
    let o := (Masks.exactMask (F k) h.1).mpr h.2
    let P := Counter92.params T (Counter92.oracleAcc (F k)) (goodDigest (F k) o) (oth k)
    Pr[detBad (Counter92.physical (Counter92.decode (F k))) | detGame P (adv k) q (2^40)]
  else 1

/-- UNTESTED. `mixed` at tape length `T`. -/
def mixedAt := expectedValue keys (atKeyAt F q oth adv T)

/-- UNTESTED. Compatibility with the original at `T = 2^26`. -/
theorem atKeyAt_26 : atKeyAt F q oth adv (2^26) = atKey F q oth adv := rfl

/-- UNTESTED. Compatibility with the original at `T = 2^26`. -/
theorem mixedAt_26 : mixedAt keys F q oth adv (2^26) = mixed keys F q oth adv := rfl

#print axioms mixedAt_26
end
end Short2755.Primary.RootGame.CellChoice.Build
