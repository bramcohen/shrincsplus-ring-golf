import RootHighBind
import HighScaled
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
local notation "μ" => shared ν a F o w (2^26) q A D oth adv
local notation "I" => Index92 a F o w q oth adv


theorem highScaled (hw : w ∈ tightTable) {v : ℚ} (hv : 1 ≤ v) (test : HighTail.Scaled.checks v) :
    (μ).ev (weightedHigh a F o w q oth adv) ≤ v * HighTail.Scaled.total w := by
  rw [Counter92.shared,jointLaw.ev]
  refine (RootGame.mono _ (g:=fun _ => v * HighTail.Scaled.total w) ?_).trans_eq (RootGame.const _ _)
  intro k
  exact HighTail.Scaled.folded (a k) (fun p => HighTail.excess (cls p))
    (fun p => Counter92.atPosition ((D) k) (Counter92.decode (F k)) p
      (2^26) ((A) k) (oth k) (adv k) q (2^40) w.cap)
    hv w hw _ (fun p => Counter92.bucketPrice (draw (a k)) ((D) k) (Counter92.decode (F k)) p
      (2^26) ((A) k) (oth k) (adv k) q (2^40) w.cap
      (goodGives (F k) (o k)) (HighTail.excess (cls p)) (HighTail.positive _))
    (fun p _ => HighTail.Scaled.sufficient hv test _)

theorem chargeScaled (hw : w ∈ tightTable) {v : ℚ} (hv : 1 ≤ v) (test : HighTail.Scaled.checks v)
    (fire : I → ℚ) (hf : (μ).ev fire ≤ Cap.F w) :
    (μ).ev (charge a F o w q oth adv fire) ≤ acc*(v*((894/1000)*Cap.U w)) + Cap.F w := by
  unfold charge
  rw [RootGame.add,RootGame.mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((highScaled ν a F o w q oth adv hw hv test).trans (mul_le_mul_of_nonneg_left (HighTail.Scaled.budget w hw) (by linarith : 0 ≤ v)))
    (by decide +kernel)) hf
#print axioms chargeScaled
end
end Short2755.Primary.RootGame.CellChoice.Build
