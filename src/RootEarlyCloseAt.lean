import RootEarlyClose
import RootEarlySharedAt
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

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))

/-! UNTESTED. `scan92` at fuel n+1 with the same tape length n+1: the joint law is `Counter92.sharedAt ... n`
(key reweighted by `CountCert.scansAt (n+1)`), indexed by `IndexAt (n+1)`. -/

/-- UNTESTED. Scan marginal of the fuel n+1 joint law. -/
theorem scan92At (n : ℕ) :
    Assemble.scanMarginal (CountCert.scansAt ν a F o (n+1)) w
      (Counter92.sharedAt ν a F o w (n+1) q A D oth adv n)
      (observe w (n+1) q A D oth adv (fun k => Counter92.decode (F k))) :=
  Counter92.sharedScanAt ν a F o w (n+1) q A D oth adv _ n (fun k => goodGives (F k) (o k))

#print axioms scan92At
end
end Short2755.Primary.RootGame.CellChoice.Build
