import RootPrefixActualAt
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

/-! UNTESTED. The omitted-prefix bound `omittedFrom` with an arbitrary key law `κ` and tape length `T`: the joint
law is `jointLaw κ (Counter92.fiber w T ...)` and its count is `jointLaw.count` of `Counter92.tapeCount T`. With
`κ = Counter92.keyAt ... n` this is the law `Counter92.sharedAt ... n` of the scans at fuel n+1, so `T = 2^25`,
`n+1 = 2^25` gives the 2^25 version; no hypothesis about the 2^26 parameters is used. -/

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (κ : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest) (T : ℕ)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))
local notation "μ" => jointLaw κ (Counter92.fiber w T q A D oth adv)
local notation "c" => jointLaw.count κ (Counter92.fiber w T q A D oth adv)
  (fun k => Counter92.tapeCount T ((A) k) ((D) k) (oth k) (adv k) q (2^40) w.cap)
local notation "B" => flagAt a F o w q oth adv T
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Xk)
open scoped Classical
open PrefixMean

/-- UNTESTED. `earlyPrefix` at tape length `T`. -/
def earlyPrefixAt (i : IndexAt a F o w q oth adv T) : ℚ :=
  HighTail.weighted (a i.1) (fun p => full (cls p))
    (fun p => Counter92.prefixAt ((D) i.1) (Counter92.decode (F i.1)) p
      T ((A) i.1) (oth i.1) (adv i.1) q (2^40) w.cap) i.2

/-- UNTESTED. `prefixAvg` for key law `κ` and tape length `T`. -/
theorem prefixAvgKeyed :
    (μ).ev (earlyPrefixAt a F o w q oth adv T) =
      κ.ev (fun k => PrefixMean.average (a k) (min q (2^40)+w.cap)) := by
  rw [jointLaw.ev]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change (Counter92.fiber w T q A D oth adv k).ev
    (fun i => earlyPrefixAt a F o w q oth adv T ⟨k,i⟩) = PrefixMean.average (a k) _
  unfold earlyPrefixAt HighTail.weighted PrefixMean.average
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have h := Counter92.prefixPrice (draw (a k)) ((D) k) (Counter92.decode (F k)) p
    T ((A) k) (oth k) (adv k) q (2^40) w.cap
    (goodGives (F k) (o k)) (full (cls p)) (PrefixMean.positive _)
  rw [←h,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- UNTESTED. `prefixBudget` for key law `κ` and tape length `T`. -/
theorem prefixBudgetKeyed (lim : w.cap ≤ 71761947897)
    (raw : κ.ev (fun k => PrefixMean.average (a k) (2^40+w.cap)) ≤ 1/2/scale) :
    (μ).ev (earlyPrefixAt a F o w q oth adv T) ≤
      ((min q (2^40) + w.cap : ℕ):ℚ)*16*(1/2/scale)/(2^40+w.cap) ∧
    (2^40 ≤ q → (μ).ev (earlyPrefixAt a F o w q oth adv T) ≤ 1/2/scale) := by
  rw [prefixAvgKeyed κ a F o w q oth adv T]
  refine ⟨?_,fun h => by rw [min_eq_right h]; exact raw⟩
  have h := RootGame.mono κ (fun k => PrefixMean.folded (a k)
    (min q (2^40)+w.cap) (2^40+w.cap) (by omega) (by omega))
  rw [RootGame.mul,RootGame.mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left raw (by positivity))

omit [Fintype Msg] in
/-- UNTESTED. `flagged` for key law `κ` and tape length `T`. -/
theorem flaggedKeyed (m : ℕ) (hm : m ≤ w.cap) :
    (μ).ev (PrefixMean.marks B m) ≤ m * κ.ev (fun k =>
      PrefixMean.average (a k) (min q (2^40)+w.cap)) := by
  rw [jointLaw.ev,←RootGame.mul]
  apply RootGame.mono
  intro k
  exact Counter92.markedMean (a k) T ((A) k) ((D) k) (oth k) (adv k) q (2^40)
    w.cap (Counter92.decode (F k)) (goodGives (F k) (o k)) hm

/-- UNTESTED. `omittedFrom` for key law `κ` and tape length `T`; proof as in `omittedFrom`. -/
theorem omittedFromKeyed (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    (raw : ∀ k, PrefixMean.average (a k) (2^40+w.cap) ≤ 1/2/scale) :
    (μ).ev (terminalCost (c).n w (PrefixMean.share c B)) ≤ q*PrefixMean.fee w := by
  have bd := prefixBudgetKeyed κ a F o w q oth adv T (PrefixMean.numeric w hw).1
    ((RootGame.mono _ raw).trans_eq (RootGame.const _ _))
  rw [prefixAvgKeyed κ a F o w q oth adv T] at bd
  by_cases big : 2^48 ≤ q
  · have lo : w.lo ≤ q := by
      rcases l with u|rfl
      · exact u
      · exact le_trans (by decide +kernel) big
    exact PrefixMean.markRegular c B w hw lo big h
      ((flaggedKeyed κ a F o w q oth adv T w.cap le_rfl).trans
        (mul_le_mul_of_nonneg_left (bd.2 (le_trans (by decide) big)) (by positivity)))
  have e : w = tightG := by
    by_contra ne
    exact big (((PrefixMean.numeric w hw).2.2.2 ne).1.trans (l.resolve_right ne))
  subst w
  refine PrefixMean.markShort _ _ low (le_of_not_ge big) ?_
  refine (flaggedKeyed κ a F o tightG q oth adv T 8 (by decide +kernel)).trans ?_
  rw [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine bd.1.trans ?_
  have := scale_pos
  change (((min q (2^40)+1024:ℕ):ℚ)*16*(1/2/scale)/(2^40+((1024:ℕ):ℚ))) ≤ _
  rw [Nat.cast_add,Nat.cast_ofNat]
  gcongr
  exact min_le_left _ _

#print axioms prefixBudgetKeyed
#print axioms flaggedKeyed
#print axioms omittedFromKeyed
end
end Short2755.Primary.RootGame.CellChoice.Build
