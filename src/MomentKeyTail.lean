import RootFundLimit
import RootCountSingle
import RootEarlyBind
import RootFitsModel
import RootFitsLayout
import RootGate
import Mathlib
import RootPrefixGeometry
import PrefixMean
import PrefixCap
import SeventeenCap
import TrioEarlyPool
import TrioEarlySites
import TrioSites
import ByOwner
import RootJoint
import RootAssembleLift
import RootDecode
import TrioPath
import TrioKnots
import TrioExchange
import TrioJointEvent
import TrioGrouped
import FullGuard
import PairNumbers
import PairUse
import TrioWindowRate
import TraceLabel
import BillRoll
import AliasPaid
import BlockKernel
import LaneKey
import StageAlphabet
import SingleWord
import TinyPlan
import SiblingLift
import TerminalBridge
import FlowKeys
import FlowMap
import FlowPrices
import SeamMini
import Mathlib.Algebra.Polynomial.Roots
import RootEarlyBatch
import RootEarlyDraw
import BuildTrial
import RootGameCompare
import RootFundCore
import KeyPrior
import RootFitsStages
namespace Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open FitsCert Finset OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
variable {K A : Type} [Fintype A] (keys : ProbComp K) (bad : K → Finset A)
def Joint (d k : ℕ) : Prop :=
 ∀ s : Finset A, s.card = k → Pr[fun x => s ⊆ bad x | keys] * (d:ℝ≥0∞)^k ≤ 1
theorem sumEv [DecidableEq A] (s : Finset A) (f : A → K → ℝ≥0∞) :
  expectedValue keys (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, expectedValue keys (f a) := by
 letI : DecidableEq A := Classical.typeDecidableEq A
 induction s using Finset.induction_on with
 | empty => simp [ev_const]
 | @insert a s ha ih => simp only [sum_insert ha, expectedValue_add, ih]
theorem tail {m k d b : ℕ} (joint : Joint keys bad d k)
  (km : k ≤ m) (hd : 0 < d)
  (num : (Fintype.card A).descFactorial k * 2^b ≤ m.descFactorial k * d^k) :
  Pr[fun x => m ≤ (bad x).card | keys] * 2^b ≤ 1 := by
 let S := (univ : Finset A).powersetCard k
 have h (x : K) : ind (m ≤ (bad x).card) * (m.choose k : ℝ≥0∞) ≤
   ∑ s ∈ S, ind (s ⊆ bad x) := by
  by_cases hx : m ≤ (bad x).card
  · rw [ind_of hx,one_mul]
    calc
     _ ≤ ((bad x).card.choose k : ℝ≥0∞) := by exact_mod_cast Nat.choose_le_choose k hx
     _ = ∑ s ∈ (bad x).powersetCard k, ind (s ⊆ bad x) := by
       rw [sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun s hs => ind_of (mem_powersetCard.mp hs).1)]
       simp
     _ ≤ _ := sum_le_sum_of_subset (fun s hs =>
       mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩)
  · rw [ind_of_not hx,zero_mul]; exact bot_le
 have e := expectedValue_mono_of_support (mx:=keys) (fun x _ => h x)
 rw [expectedValue_mul_const,sumEv keys S (fun s x => ind (s ⊆ bad x))] at e
 have bound : (∑ s ∈ S, expectedValue keys (fun x => ind (s ⊆ bad x))) * (d:ℝ≥0∞)^k ≤
   ((Fintype.card A).choose k : ℝ≥0∞) := by
  rw [sum_mul]
  refine le_trans (b:=∑ _s ∈ S, (1:ℝ≥0∞)) (sum_le_sum ?_) (by simp [S])
  intro s hs
  have a := joint s (mem_powersetCard.mp hs).2
  rw [probEvent_eq_ev_ind] at a
  exact a
 rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
     mul_assoc,mul_assoc] at num
 have n := Nat.le_of_mul_le_mul_left num (Nat.factorial_pos k)
 have nn : ((Fintype.card A).choose k : ℝ≥0∞) * 2^b ≤ (m.choose k : ℝ≥0∞) * (d:ℝ≥0∞)^k := by
  exact_mod_cast n
 rw [probEvent_eq_ev_ind]
 have pos : 0 < m.choose k := Nat.choose_pos km
 apply (ENNReal.mul_le_mul_iff_left (show (m.choose k : ℝ≥0∞) * (d:ℝ≥0∞)^k ≠ 0 by positivity)
  (by finiteness)).mp
 rw [one_mul]
 refine le_trans ?_ nn
 rw [show ∀ a b c d : ℝ≥0∞, a*b*(c*d) = a*c*d*b by intros; ac_rfl]
 exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right e (bot_le)).trans bound) (bot_le)
#print axioms tail
end
end Short2755.Primary.RootGame.CellChoice.Build.KeyTail
