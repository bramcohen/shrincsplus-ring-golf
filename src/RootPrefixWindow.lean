import RootPrefixActual
import RootPrefixFull
import RootPrefixReal
import PrefixMain
import HighBandsReal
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
theorem prefixTerminal (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    {v : ℚ} (hv : 1 ≤ v) (lim : v*(323/1000) ≤ 1)
    (test : HighTail.Bands.checks v) (num : both w id ≤ RootInactive.room w) :
    (μ).ev (terminalCost (c).n w (earlyPrefix a F o w q oth adv)) ≤ q*PrefixMean.fee w := by
  have raw := PrefixMean.complete ν a w hw num hv test lim
  have bd := prefixBudget ν a F o w q oth adv (PrefixMean.numeric w hw).1
    ((RootGame.mono _ raw).trans_eq (RootGame.const _ _))
  exact PrefixMean.terminal c w hw low l h _ (fun i => (prefixUnit a F o w q oth adv i).1)
    (fun i => (prefixUnit a F o w q oth adv i).2) bd.1 bd.2

def prefixInputs (p : ℚ) (z : Row → ℚ) (hz : 0 ≤ z w) : Prop :=
  ∃ (fire : I → ℚ) (hn : ∀ i, 0 ≤ fire i) (d : Costs μ)
    (α : Law I) (y : I → ℕ) (g : I → ℕ → Fin 5 → ℚ) (r : I → ℚ),
    (μ).ev fire ≤ Cap.F w ∧
    (d.early = earlyPrefix a F o w q oth adv ∨
     d.early = PrefixMean.share c (flag a F o w q oth adv)) ∧
    (∀ i u j, 0 ≤ g i u j) ∧
    p ≤ α.ev (fun i => uniform (y i) (g i)) ∧
    α.ev (fun i => rectangle (g i)) ≤ (μ).ev (fun i => rectangle (g i) + 2*d.dead i) ∧
    (∀ i, rectangle (g i) + 2*d.dead i ≤ upper (trial xs (z w)
      (charge a F o w q oth adv fire) hz (nonneg a F o w q oth adv fire hn) c d) w r i) ∧
    (μ).ev r ≤ leftOver q

theorem prefixWindow (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u) (budget : v*(323/1000)+u ≤ 1)
    (test : HighTail.Bands.checks v) (p : ℚ) (z : Row → ℚ) (hz : 0 ≤ z w)
    (num : both w id + z w ≤ RootInactive.room w)
    (b : ℚ) (hb : (w,b) ∈ AllRows.rows)
    (cost : both w price + z w ≤ PrefixMean.limit w b + u*Net.high w)
    (inputs : prefixInputs ν a F o w q oth adv p z hz) :
    p ≤ q * (1/2^127) := by
  obtain ⟨fire,hn,d,α,y,g,r,hf,early,nn,pay,loss,cap,tail⟩ := inputs
  have hpos := nonneg a F o w q oth adv fire hn
  have high := chargeBands ν a F o w q oth adv hw hv test fire hf
  have h0 := (Net.room w hw).1
  have net : (μ).ev (charge a F o w q oth adv fire) + u*Net.high w/2^127 ≤
      acc*Cap.U w + Cap.F w := by
    have h1 := mul_le_mul_of_nonneg_right budget h0
    unfold Net.high at h1 ⊢
    linarith only [high,h1]
  have he : (μ).ev (terminalCost (c).n w d.early) ≤ q*PrefixMean.fee w := by
    have lim : v*(323/1000) ≤ 1 := by linarith only [budget,hu]
    have small := (le_add_of_nonneg_right hz).trans num
    rcases early with e|e <;> rw [e]
    · exact prefixTerminal ν a F o w q oth adv hw low l h hv lim test small
    · exact omittedTerminal ν a F o w q oth adv hw low l h hv lim test small
  have mean := Prefix.mainMean (CountCert.scans ν a F o) hw π
    (scan92 ν a F o w q oth adv) _ _ hz hpos c d _ _ (mul_nonneg hu h0) num cost net
  exact Prefix.compareAt (trial xs (z w) (charge a F o w q oth adv fire) hz hpos c d)
    w b hb low l mean he p 0 (Columns.mix α y g)
    (fun i => rectangle (g i) + 2*d.dead i) r (Columns.nonnegative α y g nn)
    (pay.trans_eq (Columns.original α y g).symm) ((Columns.padded α y g).le.trans loss) cap tail
#print axioms prefixTerminal
#print axioms prefixWindow
end
end Short2755.Primary.RootGame.CellChoice.Build
