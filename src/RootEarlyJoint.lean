import RootEarlyCondition
import RootEarlyActual
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open AllRows AllRows.KeyPrior
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open OracleComp
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {K Msg D : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (F : K → Frozen) (hp : 0 < ν.ev (gate F)) (w : Row)
    (T q l : ℕ) (acc : K → ProbComp Bool) (dist : K → ProbComp D)
    (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg D)

def kernel (x : State K w) := (actual T (acc x.1) (dist x.1) (oth x.1) (adv x.1) q l).law
local notation "κ" => kernel w T q l acc dist oth adv
def jointCount : FactorialCount (successful ν F hp w (rawProject ν w κ)) q :=
  successfulCount ν F hp w κ
    (fun x => actualCount T (acc x.1) (dist x.1) (oth x.1) (adv x.1) q l)
theorem jointScan : Assemble.scanMarginal
    (CountCert.scans (accepted ν F hp) (masks ν F hp) (frozen ν F hp) (ordinary ν F hp))
    w (successful ν F hp w (rawProject ν w κ)) (fun z => readout F w z.1) :=
  actualProjection ν F hp w (rawProject ν w κ)
#print axioms jointCount
#print axioms jointScan
end
end Short2755.Primary.RootGame.Counter92
