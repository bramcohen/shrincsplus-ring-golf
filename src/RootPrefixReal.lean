import RootPrefixTape
import RootHighReal
import PrefixFold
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
open PrefixMean
local notation "κ" => Counter92.key ν a F o w

def earlyPrefix (i : I) : ℚ :=
  HighTail.weighted (a i.1) (fun p => full (cls p))
    (fun p => Counter92.prefixAt ((D) i.1) (Counter92.decode (F i.1)) p
      (2^26) ((A) i.1) (oth i.1) (adv i.1) q (2^40) w.cap) i.2

theorem prefixUnit (i : I) :
    0 ≤ earlyPrefix a F o w q oth adv i ∧ earlyPrefix a F o w q oth adv i ≤ 1 := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg ((draw _).pos _) (PrefixMean.positive _ _)
  · unfold earlyPrefix HighTail.weighted
    refine (RootGame.mono _ ?_).trans_eq (RootGame.const _ 1)
    intro p
    refine (umean_mono ?_).trans_eq (umean_const Choice 1)
    intro t
    split <;> norm_num

theorem prefixAvg :
    (μ).ev (earlyPrefix a F o w q oth adv) =
      (κ).ev (fun k => PrefixMean.average (a k) (min q (2^40)+w.cap)) := by
  rw [Counter92.shared,jointLaw.ev]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change (Counter92.fiber w (2^26) q A D oth adv k).ev
    (fun i => earlyPrefix a F o w q oth adv ⟨k,i⟩) = PrefixMean.average (a k) _
  unfold earlyPrefix HighTail.weighted PrefixMean.average
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have h := Counter92.prefixPrice (draw (a k)) ((D) k) (Counter92.decode (F k)) p
    (2^26) ((A) k) (oth k) (adv k) q (2^40) w.cap
    (goodGives (F k) (o k)) (full (cls p)) (PrefixMean.positive _)
  rw [←h,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem prefixBudget (lim : w.cap ≤ 71761947897)
    (raw : (κ).ev (fun k => PrefixMean.average (a k) (2^40+w.cap)) ≤ 1/2/scale) :
    (μ).ev (earlyPrefix a F o w q oth adv) ≤
      ((min q (2^40) + w.cap : ℕ):ℚ)*16*(1/2/scale)/(2^40+w.cap) ∧
    (2^40 ≤ q → (μ).ev (earlyPrefix a F o w q oth adv) ≤ 1/2/scale) := by
  rw [prefixAvg ν a F o w q oth adv]
  refine ⟨?_,fun h => by rw [min_eq_right h]; exact raw⟩
  have h := RootGame.mono κ (fun k => PrefixMean.folded (a k)
    (min q (2^40)+w.cap) (2^40+w.cap) (by omega) (by omega))
  rw [RootGame.mul,RootGame.mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left raw (by positivity))
#print axioms prefixUnit
#print axioms prefixBudget
end
end Short2755.Primary.RootGame.CellChoice.Build
