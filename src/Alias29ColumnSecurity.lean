import Alias29ColumnStage
import Alias29ColumnContest
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open CellChoice.Build CellChoice.Build.KeyTail
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf
abbrev Algorithms := Programs candidate.sizes
abbrev Player := Adversary candidate.sizes

/-- A reduction per opponent and budget. Placement of lower information before
the independent top tables is explicit in the kernel type. -/
structure Reduction (ideal : Algorithms) (player : Player) (Q : ℕ) where
  K : Type
  I : Type
  Msg : Type
  [finite : Fintype Msg]
  [dec : DecidableEq Msg]
  keys : ProbComp K
  f : K → Failures
  u : K → Key
  adv : K → Adv Salt Msg Answer
  n : ℕ
  lower : K → ProbComp I
  plan : I → Column.Top.Plan Sites
  reward : I → (Sites → Ans) → Ans → ℚ
  nn : ∀ i x y, 0 ≤ reward i x y
  hn : n ≤ 2^41
  laws : Laws keys f
  gap : K → ℝ≥0∞
  exceptional : K → ℝ≥0∞
  traces : ∀ k, Charged f u adv (Q-2) n k
    (Experiment.actual lower plan reward k - gap k - exceptional k)
  rest : expectedValue keys exceptional ≤ ENNReal.ofReal (residualBudget:ℝ)
  small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap (Q-2):ℝ)
  simulate : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment ideal player] ≤
    externalSearch keys lower plan reward + ENNReal.ofReal (Stopped.extras Q:ℝ)

theorem normalize (Q : ℕ) :
    ENNReal.ofReal ((Q*(1/2^127):ℚ):ℝ) = (Q:ℝ≥0∞)/2^SECURITY_BITS := by
  unfold SECURITY_BITS
  rw [mul_one_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
include L in
theorem Ledger.security (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security := by
  refine security_of_ideal (ideal:=ideal) ?_ out fund
  intro player Q hQ
  rw [←normalize]
  by_cases low : 3 ≤ Q
  · by_cases hi : Q ≤ 2^127
    · obtain ⟨r⟩ := red player Q low hi
      letI := r.finite
      letI := r.dec
      exact Stopped.includeExceptions Q (by omega) hi
        (L.externalSearchBound r.keys r.f r.u r.adv (Q-2) r.n r.lower r.plan r.reward r.nn
          (by omega) (by omega) r.hn r.laws r.gap r.exceptional r.traces r.rest r.small) r.simulate
    refine probEvent_le_one.trans ?_
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have le : (2:ℚ)^127 ≤ Q := by exact_mod_cast (le_of_not_ge hi)
    have : (1:ℚ) ≤ Q*(1/2^127) := by rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]; exact le
    exact_mod_cast this
  rw [security_below_keygen_of ideal 3 kg player Q (by omega)]
  exact bot_le
#print axioms Ledger.security
end
end Short2755.Primary.RootGame.Alias29.External
