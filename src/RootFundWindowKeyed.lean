import RootFundWindow
import RootMainKeyed
import HighBandsKeyed
import HighScaledKeyed
import RootEarlyCloseAt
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

/-! UNTESTED. `fundWindow` for an arbitrary key law `κ`, tape length `T` and count-certificate process `B`
whose scan marginal the joint law carries; all other hypotheses are those of `fundWindow`. `fundWindowAt n`
instantiates the scans at fuel n+1 (`κ = Counter92.keyAt ... n`, `T = n+1`, `B = CountCert.scansAt (n+1)`,
scan marginal `scan92At`); `n+1 = 2^25` is the shorter service. -/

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
local notation "H" => chargeT a F o w q oth adv T (fun _ => 0)
local notation "hn" => nonnegT a F o w q oth adv T (fun _ => 0) (fun _ => le_rfl)
local notation "d₀" => pureCostKeyed κ a F o w q oth adv T

/-- UNTESTED. `fundWindow` for key law `κ`, tape length `T` and process `B`. -/
theorem fundWindowKeyed (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u) (test : PrefixMean.endpoints v u) (p : ℚ) (z : Row → ℚ) (hz : 0 ≤ z w)
    (num : both w id + z w ≤ RootInactive.room w)
    (b : ℚ) (hb : (w,b) ∈ AllRows.rows)
    (cost : both w price + z w ≤ PrefixMean.limit w b + u*Net.high w)

    (B : CountCert.Process (layout ν a)) (scan : Assemble.scanMarginal B w μ π)
    (pay : p ≤ (μ).ev (measuredT a F o w q oth adv T)) : Prefix.loaded q p ≤ q*(1/2^127) := by
  let fire := fun _ : I => (0:ℚ)
  have hf : (μ).ev fire ≤ Cap.F w := by
    unfold fire
    rw [RootGame.const]
    simp [tightTable] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h0 := (Net.room w hw).1
  have net : (μ).ev (chargeT a F o w q oth adv T fire) + u*Net.high w/2^127 ≤
      acc*Cap.U w + Cap.F w := by
    rcases test with ⟨check,budget⟩|⟨check,budget⟩
    · have high := chargeBandsKeyed κ a F o w q oth adv T hw hv check fire hf
      have h1 := mul_le_mul_of_nonneg_right budget h0
      unfold Net.high at h1 ⊢
      linarith only [high,h1]
    · have high := chargeScaledKeyed κ a F o w q oth adv T hw hv check fire hf
      have h1 := mul_le_mul_of_nonneg_right budget h0
      unfold Net.high at h1 ⊢
      linarith only [high,h1]
  have he := omittedFromKeyed κ a F o w q oth adv T hw low l h
    (PrefixMean.completeEndpoints ν a w hw ((le_add_of_nonneg_right hz).trans num) hv hu test)
  have mean := Prefix.mainMean B hw π
    scan _ _ hz hn c d₀ _ _ (mul_nonneg hu h0) num cost net
  exact Prefix.funded (trial xs (z w) H hz hn c d₀) w b hb low l mean he p
    (pay.trans (mainPaidKeyed ν κ a F o w q oth adv T _ hz))
#print axioms fundWindowKeyed

/-- UNTESTED. `fundWindow` with the scans at fuel n+1 and tape length n+1. -/
theorem fundWindowAt (n : ℕ) (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u) (test : PrefixMean.endpoints v u) (p : ℚ) (z : Row → ℚ) (hz : 0 ≤ z w)
    (num : both w id + z w ≤ RootInactive.room w)
    (b : ℚ) (hb : (w,b) ∈ AllRows.rows)
    (cost : both w price + z w ≤ PrefixMean.limit w b + u*Net.high w)
    (pay : p ≤ (Counter92.sharedAt ν a F o w (n+1) q A D oth adv n).ev
      (measuredT a F o w q oth adv (n+1))) : Prefix.loaded q p ≤ q*(1/2^127) :=
  fundWindowKeyed ν (Counter92.keyAt ν a F o w n) a F o w q oth adv (n+1) hw low l h hv hu test p z hz
    num b hb cost (CountCert.scansAt ν a F o (n+1)) (scan92At ν a F o w q oth adv n) pay
#print axioms fundWindowAt
end
end Short2755.Primary.RootGame.CellChoice.Build
