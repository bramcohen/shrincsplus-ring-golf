import RootMainReal
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount observe goodDigest Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

def oneKey : Law Unit where
  wt _ := 1
  pos _ := zero_le_one
  unit := by simp

variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (a : Bad) (F : Frozen) (o : Ordinary F a)
    (q : ℕ) (oth : ProbComp Bool) (adv : Adv Salt Msg Digest)

local notation "A" => Counter92.oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => Counter92.params (2^26) A D oth

end
end Short2755.Primary.RootGame.CellChoice.Build
