import HighScaledReal
import RootHighBindAt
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

/-! UNTESTED. `highScaled` and `chargeScaled` for an arbitrary key law `κ` and tape length `T`, on the joint law
`jointLaw κ (Counter92.fiber w T ...)`; with `κ = Counter92.keyAt ... n` this is `Counter92.sharedAt ... n`.
Proofs as in HighScaledReal. -/

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (κ : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest) (T : ℕ)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))
local notation "μ" => jointLaw κ (Counter92.fiber w T q A D oth adv)

theorem highScaledKeyed (hw : w ∈ tightTable) {v : ℚ} (hv : 1 ≤ v) (test : HighTail.Scaled.checks v) :
    (μ).ev (weightedHighT a F o w q oth adv T) ≤ v * HighTail.Scaled.total w := by
  rw [jointLaw.ev]
  refine (RootGame.mono _ (g:=fun _ => v * HighTail.Scaled.total w) ?_).trans_eq (RootGame.const _ _)
  intro k
  exact HighTail.Scaled.folded (a k) (fun p => HighTail.excess (cls p))
    (fun p => Counter92.atPosition ((D) k) (Counter92.decode (F k)) p
      T ((A) k) (oth k) (adv k) q (2^40) w.cap)
    hv w hw _ (fun p => Counter92.bucketPrice (draw (a k)) ((D) k) (Counter92.decode (F k)) p
      T ((A) k) (oth k) (adv k) q (2^40) w.cap
      (goodGives (F k) (o k)) (HighTail.excess (cls p)) (HighTail.positive _))
    (fun p _ => HighTail.Scaled.sufficient hv test _)

theorem chargeScaledKeyed (hw : w ∈ tightTable) {v : ℚ} (hv : 1 ≤ v) (test : HighTail.Scaled.checks v)
    (fire : IndexAt a F o w q oth adv T → ℚ) (hf : (μ).ev fire ≤ Cap.F w) :
    (μ).ev (chargeT a F o w q oth adv T fire) ≤ acc*(v*((894/1000)*Cap.U w)) + Cap.F w := by
  unfold chargeT
  rw [RootGame.add,RootGame.mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((highScaledKeyed κ a F o w q oth adv T hw hv test).trans (mul_le_mul_of_nonneg_left (HighTail.Scaled.budget w hw) (by linarith : 0 ≤ v)))
    (by decide +kernel)) hf
#print axioms chargeScaledKeyed
end
end Short2755.Primary.RootGame.CellChoice.Build
