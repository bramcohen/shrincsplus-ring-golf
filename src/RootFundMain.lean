import RootFundCore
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
local notation "c" => sharedCount ν a F o w (2^26) q A D oth adv
local notation "π" => observe w (2^26) q A D oth adv (fun k => Counter92.decode (F k))
local notation "xs" => Assemble.pull (score (layout ν a)) π
local notation "I" => Index92 a F o w q oth adv
local notation "T₀" => (fun k => Counter92.tapeSample (2^26) ((A) k) ((D) k)
  (oth k) (adv k) q (2^40) w.cap)
local notation "H" => charge a F o w q oth adv (fun _ => 0)
local notation "hn" => nonneg a F o w q oth adv (fun _ => 0) (fun _ => le_rfl)

local notation "d₀" => pureCost ν a F o w q oth adv

theorem mainPaid (z : ℚ) (hz : 0 ≤ z) :
    (μ).ev (measured a F o w q oth adv) ≤ (trial xs z H hz hn c d₀).tape.cost q +
      (μ).ev (terminalCost (c).n w (PrefixMean.share c (flag a F o w q oth adv))) := by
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
      unfold charge
      rw [add_zero]
      exact le_rfl)

  exact add_le_add (Prefix.separate q _ _ (Counter92.rateBounds _ _ _).1 h
    (t.tape.low i) (t.tape.hi i)) (le_refl (terminalCost (c).n w
       (PrefixMean.share c (flag a F o w q oth adv)) i))
#print axioms mainPaid
end
end Short2755.Primary.RootGame.CellChoice.Build
