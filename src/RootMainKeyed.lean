import RootFundMain
import RootPrefixKeyed
import RootHighBindAt
import RootMainDetachedAt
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

/-! UNTESTED. `measured`, `pureCost` and `mainPaid` for an arbitrary key law `κ` and tape length `T`: the joint
law is `jointLaw κ (Counter92.fiber w T ...)` (with `κ = Counter92.keyAt ... n` this is `Counter92.sharedAt`),
the score readout is `observe w T ...` under `layout ν a`, the charge is `chargeT` and the per-sample cost is
`Counter92.rawOnT T`. Proof of `mainPaidKeyed` as in `mainPaid`. -/

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν κ : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest) (T : ℕ)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))
local notation "μ" => jointLaw κ (Counter92.fiber w T q A D oth adv)
local notation "c" => jointLaw.count κ (Counter92.fiber w T q A D oth adv)
  (fun k => Counter92.tapeCount T ((A) k) ((D) k) (oth k) (adv k) q (2^40) w.cap)
local notation "π" => observe w T q A D oth adv (fun k => Counter92.decode (F k))
local notation "xs" => Assemble.pull (score (layout ν a)) π
local notation "I" => IndexAt a F o w q oth adv T
local notation "T₀" => (fun k => Counter92.tapeSample T ((A) k) ((D) k)
  (oth k) (adv k) q (2^40) w.cap)
local notation "H" => chargeT a F o w q oth adv T (fun _ => 0)
local notation "hn" => nonnegT a F o w q oth adv T (fun _ => 0) (fun _ => le_rfl)

/-- UNTESTED. `measured` at tape length `T`. -/
def measuredT (i : I) :=
  Counter92.rawOnT (F i.1) (o i.1) (oth i.1) (adv i.1) q (2^40) w.cap T i.2

/-- UNTESTED. `pureCost` for key law `κ` and tape length `T`. -/
def pureCostKeyed : Costs μ where
  weak _ := 0
  dead _ := 0
  early := PrefixMean.share c (flagAt a F o w q oth adv T)
  weakMean := by rw [RootGame.const]; decide +kernel
  deadMean := by rw [RootGame.const]; decide +kernel

local notation "d₀" => pureCostKeyed κ a F o w q oth adv T

/-- UNTESTED. `mainPaid` for key law `κ` and tape length `T`. -/
theorem mainPaidKeyed (z : ℚ) (hz : 0 ≤ z) :
    (μ).ev (measuredT a F o w q oth adv T) ≤ (trial xs z H hz hn c d₀).tape.cost q +
      (μ).ev (terminalCost (c).n w (PrefixMean.share c (flagAt a F o w q oth adv T))) := by
  let t := trial xs z H hz hn c d₀
  unfold Tape.cost
  change _ ≤ (μ).ev (fun i => floorQ*q+(1-(1-(t.tape.mx i-floorQ))^q)) + _
  rw [← RootGame.add]
  apply RootGame.mono
  intro i
  let sample := ((T₀) i.1).out i.2
  let raw := sample.1 ++ sample.2.1
  have h := Counter92.absorb (F i.1) (a i.1) raw xs z H i hz (hn i) (fun j => rfl)
    (by
      rw [←show acc = Alt131.acc by decide +kernel]
      unfold chargeT
      rw [add_zero]
      exact le_rfl)

  exact add_le_add (Prefix.separate q _ _ (Counter92.rateBounds _ _ _).1 h
    (t.tape.low i) (t.tape.hi i)) (le_refl (terminalCost (c).n w
       (PrefixMean.share c (flagAt a F o w q oth adv T)) i))
#print axioms mainPaidKeyed
end
end Short2755.Primary.RootGame.CellChoice.Build
