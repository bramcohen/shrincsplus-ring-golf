import RootEarlyShared
import RootCountScanAt
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput
open Offer (Frozen)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open OracleComp
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {K Msg D : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (T q : ℕ) (acc : K → ProbComp Bool) (dist : K → ProbComp D)
    (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg D) (read : K → D → P × Choice)

/-! UNTESTED. `key`, `shared`, `sharedCount`, `sharedScan` and `decodedScan` with the scans at fuel n+1: the key
law is reweighted by `CountCert.scansAt (n+1)` through `positiveAt`; the fiber, the observation and the stream
projection are the unchanged ones. -/

/-- UNTESTED. Key law reweighted by successful scans at fuel n+1. -/
def keyAt (n : ℕ) := (CountCert.updated (CountCert.scansAt ν a F o (n+1)) w (CountCert.positiveAt ν a F o n w)).ν

/-- UNTESTED. Joint law of the key at fuel n+1 and the unchanged fiber. -/
def sharedAt (n : ℕ) := jointLaw (keyAt ν a F o w n) (fiber w T q acc dist oth adv)

/-- UNTESTED. Its factorial count. -/
def sharedCountAt (n : ℕ) : FactorialCount (sharedAt ν a F o w T q acc dist oth adv n) q :=
  jointLaw.count (keyAt ν a F o w n) (fiber w T q acc dist oth adv)
    (fun k => tapeCount T (acc k) (dist k) (oth k) (adv k) q (2^40) w.cap)

/-- UNTESTED. Scan marginal of the joint law at fuel n+1. -/
theorem sharedScanAt (n : ℕ) (h : ∀ k, Gives (draw (a k)) (dist k) (read k)) :
    Assemble.scanMarginal (CountCert.scansAt ν a F o (n+1)) w (sharedAt ν a F o w T q acc dist oth adv n)
      (observe w T q acc dist oth adv read) := by
  intro g
  rw [CountCert.conditioned _ _ (CountCert.positiveAt ν a F o n w),model,mixEv,sharedAt,jointLaw.ev]
  apply congrArg (keyAt ν a F o w n).ev
  funext k
  exact streamProjection (draw (a k)) (dist k) (read k) T (acc k) (oth k) (adv k)
    q (2^40) w.cap (h k) k g

variable (strategy : K → Adv Salt Msg (P × Choice))

/-- UNTESTED. The decoded scan at fuel n+1. -/
theorem decodedScanAt (n : ℕ) :
    Assemble.scanMarginal (CountCert.scansAt ν a F o (n+1)) w
      (sharedAt ν a F o w T q acc (fun k => digest (a k)) oth strategy n)
      (observe w T q acc (fun k => digest (a k)) oth strategy (fun _ => id)) :=
  sharedScanAt ν a F o w T q acc _ oth strategy _ n (fun _ => digestGives _)

#print axioms sharedCountAt
#print axioms sharedScanAt
#print axioms decodedScanAt
end
end Short2755.Primary.RootGame.Counter92
