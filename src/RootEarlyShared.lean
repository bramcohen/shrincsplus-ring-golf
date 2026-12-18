import RootEarlyBatch
import RootEarlyDraw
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

/-- Successful scans reweight the outer key law, leaving a product of
    accepted draws given the key. Both streams are read by the game. -/
def key := (CountCert.updated (CountCert.scans ν a F o) w (CountCert.positive ν a F o w)).ν

def fiber (k : K) :=
  (tapeSample T (acc k) (dist k) (oth k) (adv k) q (2^40) w.cap).law

def shared := jointLaw (key ν a F o w) (fiber w T q acc dist oth adv)
local notation "μ" => shared ν a F o w T q acc dist oth adv

def sharedCount : FactorialCount μ q :=
  jointLaw.count (key ν a F o w) (fiber w T q acc dist oth adv)
    (fun k => tapeCount T (acc k) (dist k) (oth k) (adv k) q (2^40) w.cap)

def observe (z : Σ k, (tapeSample T (acc k) (dist k) (oth k) (adv k) q (2^40) w.cap).I) :=
  (z.1,transcript (dist z.1) (read z.1) T (acc z.1) (oth z.1) (adv z.1) q (2^40) w.cap z.2)

theorem sharedScan (h : ∀ k, Gives (draw (a k)) (dist k) (read k)) :
    Assemble.scanMarginal (CountCert.scans ν a F o) w μ (observe w T q acc dist oth adv read) := by
  intro g
  rw [CountCert.conditioned _ _ (CountCert.positive ν a F o w),model,mixEv,shared,jointLaw.ev]
  apply congrArg (key ν a F o w).ev
  funext k
  exact streamProjection (draw (a k)) (dist k) (read k) T (acc k) (oth k) (adv k)
    q (2^40) w.cap (h k) k g

theorem digestGives (b : Bad) : Gives (draw b) (digest b) id :=
  fun f hf => digestMean b f hf

variable (strategy : K → Adv Salt Msg (P × Choice))

theorem decodedScan :
    Assemble.scanMarginal (CountCert.scans ν a F o) w
      (shared ν a F o w T q acc (fun k => digest (a k)) oth strategy)
      (observe w T q acc (fun k => digest (a k)) oth strategy (fun _ => id)) :=
  sharedScan ν a F o w T q acc _ oth strategy _ (fun _ => digestGives _)

#print axioms sharedCount
#print axioms sharedScan
#print axioms decodedScan
end
end Short2755.Primary.RootGame.Counter92
