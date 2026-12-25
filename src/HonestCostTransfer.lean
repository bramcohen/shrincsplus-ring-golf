import HonestDirectMoments
import Mathlib.Algebra.BigOperators.Expect

/-! Convert real finite averages of exponential costs to the competition's
ENNReal moments, including the probability normalization of the hash table. -/

open OracleComp OracleComp.EvalDist ShrincsGolf
open scoped BigOperators

namespace Alias29.Contest
noncomputable section

/-- Written in the form used by the search and signing moment bounds. -/
def blockRate (budget : Nat) : ℝ := (2 : ℝ) ^ ((16 : ℝ) / budget)

theorem blockRate_one (budget : Nat) : 1 ≤ blockRate budget :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem blockPrice_eq (budget n : Nat) :
    blockPrice budget n = ENNReal.ofReal (blockRate budget ^ n) := by
  unfold blockPrice blockRate
  rw [← Real.rpow_mul_natCast (by norm_num), div_mul_eq_mul_div,
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
  norm_num [COMPRESSION_TAIL_PARAMETER]

/-- Sufficient condition for spending a fixed margin on extra blocks.
The premise concerns the exponential moment of the calls. A bound on
their arithmetic mean alone would not suffice. -/
theorem moment_of_spare {X : Type} [Fintype X] {budget base spare : Nat}
    (pos : 0 < budget) (fits : base + spare ≤ budget)
    (calls count : X → Nat)
    (extra : ∀ x, count x ≤ calls x + spare)
    (paid : (𝔼 x, blockRate budget ^ calls x) ≤ blockRate budget ^ base) :
    (𝔼 x, blockRate budget ^ count x) ≤ (2 : ℝ)^16 := by
  calc
    _ ≤ 𝔼 x, blockRate budget ^ calls x * blockRate budget ^ spare := by
      apply Finset.expect_le_expect
      intro x _
      rw [← pow_add]
      exact pow_le_pow_right₀ (blockRate_one _) (extra x)
    _ ≤ blockRate budget ^ base * blockRate budget ^ spare := by
      rw [← Finset.expect_mul]
      exact mul_le_mul_of_nonneg_right paid (pow_nonneg (zero_le_one.trans (blockRate_one _)) _)
    _ ≤ blockRate budget ^ budget := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (blockRate_one _) fits
    _ = (2 : ℝ)^16 := by
      rw [blockRate, ← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by positivity)]
      norm_num

theorem table_average (D : Finset Query) (f : (D → BitVec 256) → ℝ)
    (hf : ∀ g, 0 ≤ f g) :
    expectedValue (tableDraw D) (fun g => ENNReal.ofReal (f g)) =
      ENNReal.ofReal (𝔼 g, f g) := by
  classical
  let _ := tableSampler D
  rw [expectedValue_def, tsum_fintype, Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast (Fintype.card_pos (α := (D → BitVec 256)))),
    ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun g _ => hf g), div_eq_mul_inv, mul_comm,
    Finset.mul_sum]
  simp only [tableDraw, probOutput_uniformSample]

theorem table_probability (D : Finset Query) (bad : (D → BitVec 256) → Prop)
    [DecidablePred bad] :
    Pr[bad | tableDraw D] = ENNReal.ofReal (𝔼 g, if bad g then (1 : ℝ) else 0) := by
  rw [← table_average D _ (by intro g; split <;> norm_num), ← expectedValue_ite_one]
  apply congrArg (expectedValue (tableDraw D))
  funext g
  split <;> simp

/-- The model may overcharge or continue past a machine cutoff. Its count
must price every compression, including those on unsuccessful paths. -/
structure CostBound {α : Type} (p : OracleComp HashSpec (RunResult α)) (budget : Nat) where
  queries : Finset Query
  covers : footprint (liftM p : OracleComp World (RunResult α)) ⊆ queries
  count : (queries → BitVec 256) → Nat
  dominates : ∀ g, (evalWithAnswerFn (extend queries ∅ g) p).compressions ≤ count g
  moment : (𝔼 g, blockRate budget ^ count g) ≤ (2 : ℝ) ^ 16

namespace CostBound
variable {α : Type} {p : OracleComp HashSpec (RunResult α)} {budget : Nat}

theorem direct (model : CostBound p budget) :
    expectedValue (withRandomOracle p) (fun r => blockPrice budget r.compressions) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [expectedValue_congr (evalSPMF_ext_iff.mp
    (withRandomOracle_eager p model.queries model.covers)), expectedValue_map]
  refine (expectedValue_mono (tableDraw model.queries)
    (h := fun g => blockPrice budget (model.count g))
    (fun g => blockPrice_mono budget (model.dominates g))).trans ?_
  simp_rw [blockPrice_eq]
  rw [table_average _ _ (fun g => pow_nonneg (zero_le_one.trans (blockRate_one _)) _)]
  refine (ENNReal.ofReal_le_ofReal model.moment).trans ?_
  rw [ENNReal.ofReal_pow (by norm_num)]
  norm_num [COMPRESSION_TAIL_PARAMETER]

open ShrincsGolfCandidate.S2795.Machine.Base (ExecSim)

/-- For either image, the simulation converts the charge comparison into a
bound on the ideal's calls plus the extra blocks of multi-block queries. -/
def of_sim (s : Submission) (program : Program) (input : Input s.sizes program)
    {β : Type} {ideal : OracleComp HashSpec β}
    {R : Riscv.Execution → β → Nat → Nat → Prop}
    (sim : ExecSim R (Riscv.execute (s.image program) CYCLE_LIMIT
      (initialState s program input)) ideal)
    (D : Finset Query)
    (covers : footprint (liftM (s.run program input) : OracleComp World _) ⊆ D)
    (count : (D → BitVec 256) → Nat)
    (bound : ∀ g, let h := extend D ∅ g
      calls h ideal + extraBlocks h ideal ≤ count g)
    (moment : (𝔼 g, blockRate budget ^ count g) ≤ (2 : ℝ) ^ 16) :
    CostBound (s.run program input) budget where
  queries := D
  covers := covers
  count := count
  dominates g := by
    rw [s.run_compressions, Riscv.execute_compressions, sim.compBlocks_eq, compBlocks_eq_calls_add]
    exact bound g
  moment := moment

end CostBound
#print axioms blockRate_one
#print axioms blockPrice_eq
#print axioms moment_of_spare
#print axioms table_average
#print axioms table_probability
#print axioms CostBound.direct
#print axioms CostBound.of_sim
end
end Alias29.Contest

namespace ShrincsGolf.Submission
open Alias29.Contest

theorem compressionBudgets_of_costBounds (s : Submission)
    (kg : ∀ sk : SecretKey, CostBound (s.run .keygen sk) BUDGET_KEYGEN)
    (sign : ∀ (sk : SecretKey) (m : Message), CostBound (s.run .sign (sk, m)) BUDGET_SIGN) :
    s.CompressionBudgets := by
  rw [s.compressionBudgets_iff]
  constructor
  · intro sk
    rw [s.keygenMoment_eq_direct]
    exact (kg sk).direct
  · intro sk
    exact (s.signMoment_le_direct sk).trans
      (expectedValue_le_of_le _ (fun m => (sign sk m).direct))

#print axioms compressionBudgets_of_costBounds
end ShrincsGolf.Submission
