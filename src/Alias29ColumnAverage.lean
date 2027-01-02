import Alias29ColumnOrdered
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
open _root_.Alias29.Digest Batch
open CellChoice.Build CellChoice.Build.KeyTail
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf
open Experiment
open _root_.Alias29.Shortage
structure Screen (ideal : Algorithms) (player : Player) (Q : ℕ) where
  D : Finset Query
  A : Type
  setup : Final.Setup D A
  includes : domain ideal player ⊆ D
  other : Pay D
  pos : ∀ z v y, 0 ≤ other z v y
  bound : expectedValue (original D) (charged D other) ≤
      ENNReal.ofReal (Stopped.otherExtras Q:ℝ)
  K : Type
  Msg : Type
  [finite : Fintype Msg]
  [dec : DecidableEq Msg]
  keys : ProbComp K
  lower : K → ProbComp (Seed D)
  prior : 𝒮[keys >>= lower] = 𝒮[original D]
  f : K → Failures
  u : K → Key
  adv : K → Adv Salt Msg Answer
  n : ℕ
  hn : n ≤ 2^41
  laws : Laws keys f
  gap : K → ℝ≥0∞
  exceptional : K → ℝ≥0∞
  traces : ∀ k, Charged f u adv (Q-2) n k
    (Experiment.actual lower (Final.search setup).plan (remaining ideal player Q D (Final.search setup).order ((Final.search setup).total other)) k -
      gap k - exceptional k)
  rest : expectedValue keys exceptional ≤ ENNReal.ofReal (residualBudget:ℝ)
  small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap (Q-2):ℝ)

variable {ideal : Algorithms} {player : Player} {Q : ℕ}
def Screen.audit (s : Screen ideal player Q) : Audit ideal player Q :=
  letI := s.finite
  letI := s.dec
  ⟨s.D,(Final.search s.setup).paid ideal player Q s.includes (Final.linked s.setup)
      s.other s.pos s.bound,
    s.K,s.Msg,s.keys,s.lower,s.prior,s.f,s.u,s.adv,s.n,s.hn,s.laws,s.gap,s.exceptional,
    s.traces,s.rest,s.small⟩
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
include L in
theorem Ledger.screened
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Screen (machinePrograms candidate) player Q)) :
    candidate.Security := by
  apply L.direct
  intro player Q lo hi
  exact (red player Q lo hi).map Screen.audit
#print axioms Ledger.screened
end

open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (keys : ProbComp K) (f : K → Failures) (u : K → Key)
    (adv : K → Adv Salt Msg Answer) (q n : ℕ)
open Refined (reducedTier)
open Alt131.Bucket
open _root_.Alias29.Shortage (Ans)
open ShrincsGolfCandidate.CodeW
local instance : Fintype (Sites → Ans) := entries Sites
variable {I : Type} (lower : K → ProbComp I) (plan : I → Column.Top.Plan Sites)
    (reward : I → (Sites → Ans) → Ans → ℚ)
    (nn : ∀ i x y, 0 ≤ reward i x y)

include nn L in
theorem Ledger.aggregate (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f)
    (balance : expectedValue keys (Experiment.actual lower plan reward) ≤
      expectedValue keys (postedBillAt f u adv q n) + ENNReal.ofReal (lossCap q:ℝ) +
        ENNReal.ofReal (residualBudget:ℝ)) :
    externalSearch keys lower plan reward ≤ ENNReal.ofReal ((q*(1/2^127):ℚ):ℝ) := by
  let r := Classical.choice (Counter92.represented (keys >>= lower))
  have z := Experiment.bridge keys lower plan reward nn r
  let gap := fun _ : K => ENNReal.ofReal (lossCap q:ℝ)
  let total := fun k => postedBillAt f u adv q n k + gap k + ENNReal.ofReal (residualBudget:ℝ)
  have ev (x : ℝ≥0∞) : expectedValue keys (fun _ => x) = x :=
    expectedValue_const (by simp) _
  have eq : expectedValue keys total =
      expectedValue keys (postedBillAt f u adv q n) + ENNReal.ofReal (lossCap q:ℝ) +
        ENNReal.ofReal (residualBudget:ℝ) := by
    unfold total gap
    rw [expectedValue_add,expectedValue_add,ev,ev]
  have fin : expectedValue keys total ≠ ⊤ := by
    rw [eq]
    have h := L.postedMixture keys f u adv q n low hi hn laws
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top h,ENNReal.ofReal_ne_top⟩,ENNReal.ofReal_ne_top⟩
  have b := L.postedRaw keys f u adv q n (Fintype.card_fin 21549).le r.law
    (fun i => Column.Top.policy (plan (r.out i)))
    (fun i => reward (r.out i)) (fun i => nn (r.out i)) low hi hn laws
    total gap (by
      refine le_trans (expectedValue_mono keys ?_) (ev (ENNReal.ofReal (residualBudget:ℝ))).le
      intro k
      exact tsub_le_iff_right.mpr (add_comm _ _).le) (ev _).le (by
      rw [z]
      refine le_trans (ENNReal.toReal_mono fin (balance.trans_eq eq.symm)) ?_
      refine le_trans ?_ (le_add_of_nonneg_left (Rat.cast_nonneg.mpr (CellChoice.Build.padPositive q 0 le_rfl)))
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg
        (by exact_mod_cast (by decide +kernel : 1 ≤ biasFactor)))
  have pos (i : I) : 0 ≤ Column.realPay (Column.Top.policy (plan i)) (reward i) := by
    apply umean_nonneg
    intro x
    split
    · exact le_rfl
    · exact umean_nonneg (nn i x)
  have eq := r.lift (fun i => Column.realPay (Column.Top.policy (plan i)) (reward i)) pos
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr b))
  refine le_trans ?_ eq.ge
  apply expectedValue_mono
  exact fun i => (selected_eq plan reward nn i).le
#print axioms Ledger.aggregate
end
end Short2755.Primary.RootGame.Alias29.External
