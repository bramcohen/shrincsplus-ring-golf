import RootFundScheme
import RootFundMain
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

theorem fundWindow (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u) (test : PrefixMean.endpoints v u) (p : ℚ) (z : Row → ℚ) (hz : 0 ≤ z w)
    (num : both w id + z w ≤ RootInactive.room w)
    (b : ℚ) (hb : (w,b) ∈ AllRows.rows)
    (cost : both w price + z w ≤ PrefixMean.limit w b + u*Net.high w)

    (pay : p ≤ (μ).ev (measured a F o w q oth adv)) : Prefix.loaded q p ≤ q*(1/2^127) := by
  let fire := fun _ : I => (0:ℚ)
  have hf : (μ).ev fire ≤ Cap.F w := by
    unfold fire
    rw [RootGame.const]
    simp [tightTable] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h0 := (Net.room w hw).1
  have net : (μ).ev (charge a F o w q oth adv fire) + u*Net.high w/2^127 ≤
      acc*Cap.U w + Cap.F w := by
    rcases test with ⟨check,budget⟩|⟨check,budget⟩
    · have high := chargeBands ν a F o w q oth adv hw hv check fire hf
      have h1 := mul_le_mul_of_nonneg_right budget h0
      unfold Net.high at h1 ⊢
      linarith only [high,h1]
    · have high := chargeScaled ν a F o w q oth adv hw hv check fire hf
      have h1 := mul_le_mul_of_nonneg_right budget h0
      unfold Net.high at h1 ⊢
      linarith only [high,h1]
  have he := omittedFrom ν a F o w q oth adv hw low l h
    (PrefixMean.completeEndpoints ν a w hw ((le_add_of_nonneg_right hz).trans num) hv hu test)
  have mean := Prefix.mainMean (CountCert.scans ν a F o) hw π
    (scan92 ν a F o w q oth adv) _ _ hz hn c d₀ _ _ (mul_nonneg hu h0) num cost net
  exact Prefix.funded (trial xs (z w) H hz hn c d₀) w b hb low l mean he p
    (pay.trans (mainPaid ν a F o w q oth adv _ hz))
#print axioms fundWindow
end
end Short2755.Primary.RootGame.CellChoice.Build
