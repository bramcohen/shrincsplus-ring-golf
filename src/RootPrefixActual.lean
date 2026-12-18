import RootPrefixCharge
import RootPrefixFull
import RootPrefixReal
import HighBandsReal
import PrefixMarkShort
import PrefixMarkRegular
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
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Xk)
open scoped Classical
local notation "κ" => Counter92.key ν a F o w
local notation "T₀" => (fun k => Counter92.tapeSample (2^26) ((A) k) ((D) k)
  (oth k) (adv k) q (2^40) w.cap)

def flag (i : I) (j : ℕ) : Prop :=
  Xk (Counter92.physical (Counter92.decode (F i.1)))
    ((((T₀) i.1).out i.2).1.take q) (((T₀) i.1).out i.2).2.1 j
local notation "B" => flag a F o w q oth adv

omit [Fintype Msg] in
theorem flagged (m : ℕ) (hm : m ≤ w.cap) :
    (μ).ev (PrefixMean.marks B m) ≤ m * (κ).ev (fun k =>
      PrefixMean.average (a k) (min q (2^40)+w.cap)) := by
  rw [Counter92.shared,jointLaw.ev,←RootGame.mul]
  apply RootGame.mono
  intro k
  exact Counter92.markedMean (a k) (2^26) ((A) k) ((D) k) (oth k) (adv k) q (2^40)
    w.cap (Counter92.decode (F k)) (goodGives (F k) (o k)) hm

theorem omittedFrom (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    (raw : ∀ k, PrefixMean.average (a k) (2^40+w.cap) ≤ 1/2/scale) :
    (μ).ev (terminalCost (c).n w (PrefixMean.share c B)) ≤ q*PrefixMean.fee w := by
  have bd := prefixBudget ν a F o w q oth adv (PrefixMean.numeric w hw).1
    ((RootGame.mono _ raw).trans_eq (RootGame.const _ _))
  rw [prefixAvg ν a F o w q oth adv] at bd
  by_cases big : 2^48 ≤ q
  · have lo : w.lo ≤ q := by
      rcases l with u|rfl
      · exact u
      · exact le_trans (by decide +kernel) big
    exact PrefixMean.markRegular c B w hw lo big h
      ((flagged ν a F o w q oth adv w.cap le_rfl).trans
        (mul_le_mul_of_nonneg_left (bd.2 (le_trans (by decide) big)) (by positivity)))
  have e : w = tightG := by
    by_contra ne
    exact big (((PrefixMean.numeric w hw).2.2.2 ne).1.trans (l.resolve_right ne))
  subst w
  refine PrefixMean.markShort _ _ low (le_of_not_ge big) ?_
  refine (flagged ν a F o tightG q oth adv 8 (by decide +kernel)).trans ?_
  rw [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine bd.1.trans ?_
  have := scale_pos
  change (((min q (2^40)+1024:ℕ):ℚ)*16*(1/2/scale)/(2^40+((1024:ℕ):ℚ))) ≤ _
  rw [Nat.cast_add,Nat.cast_ofNat]
  gcongr
  exact min_le_left _ _

theorem omittedTerminal (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    {v : ℚ} (hv : 1 ≤ v) (lim : v*(323/1000) ≤ 1)
    (test : HighTail.Bands.checks v) (num : both w id ≤ RootInactive.room w) :
    (μ).ev (terminalCost (c).n w (PrefixMean.share c B)) ≤ q*PrefixMean.fee w := by
  exact omittedFrom ν a F o w q oth adv hw low l h (PrefixMean.complete ν a w hw num hv test lim)
#print axioms omittedTerminal
end
end Short2755.Primary.RootGame.CellChoice.Build
