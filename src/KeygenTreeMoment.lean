import Keygen2752
import HonestCostTransfer

/-! Section 3.3. For a local keygen implementation, only the top tree
contributes a variable number of blocks. Price it using its own table of
queries. The three root calls cost the same even on the fallback path. -/

open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open scoped BigOperators
set_option autoImplicit false

namespace Alias29.Contest
noncomputable section

/-- Replay the original queries while accumulating blocks, including
multi-block queries and repeated addresses. -/
def blockCount {α : Type} (p : OracleComp HashSpec α) : Nat → OracleComp HashSpec Nat :=
  OracleComp.construct (fun _ n => pure n) (fun q _ recur n =>
    hQuery q >>= fun a => recur a (n + q.blocks)) p

theorem eval_blockCount {α : Type} (p : OracleComp HashSpec α) (h : Hash) (n : Nat) :
    evalWithAnswerFn h (blockCount p n) = n + compBlocks h p := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h (blockCount (k (h q)) (n + q.blocks)) =
      n + (q.blocks + compBlocks h (k (h q)))
    rw [ih, Nat.add_assoc]

theorem footprint_blockCount {α : Type} (p : OracleComp HashSpec α) (n : Nat) :
    footprint (liftM (blockCount p n) : OracleComp World Nat) =
      footprint (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure a => rfl
  | query_bind q k ih =>
    change footprint (liftM (hQuery q >>= fun a => blockCount (k a) (n + q.blocks)) :
      OracleComp World Nat) = _
    simp only [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind]
    ext r
    change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
      fun a => liftM (blockCount (k a) (n + q.blocks))) ↔
      r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
      fun a => liftM (k a))
    simp only [mem_footprint_query_inr, ih]

theorem price_le_iff (cost : ℝ) :
    ENNReal.ofReal cost ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER ↔
      cost ≤ (2 : ℝ)^16 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤ 2^16),
    ENNReal.ofReal_pow (by norm_num)]
  norm_num [COMPRESSION_TAIL_PARAMETER]

/-- Recover a cost certificate for the honest-fields interface from a
direct moment proof. The machine table and its exact charges always work. -/
def CostBound.of_direct {α : Type} {p : OracleComp HashSpec (RunResult α)} {budget : Nat}
    (paid : expectedValue (withRandomOracle p) (fun r => blockPrice budget r.compressions) ≤
      (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER) :
    CostBound p budget where
  queries := footprint (liftM p : OracleComp World _)
  covers := Finset.Subset.refl _
  count g := (evalWithAnswerFn (extend _ ∅ g) p).compressions
  dominates _ := le_rfl
  moment := by
    rw [expectedValue_congr (evalSPMF_ext_iff.mp
      (withRandomOracle_eager p _ (Finset.Subset.refl _))), expectedValue_map] at paid
    simp_rw [blockPrice_eq] at paid
    rw [table_average _ _ (fun _ => pow_nonneg (zero_le_one.trans (blockRate_one _)) _),
      price_le_iff] at paid
    exact paid

end
end Alias29.Contest

namespace Alias29.U2752.Keygen
open Alias29.Contest
variable {A : Type} {s : Submission} {b : Budget} {d : Plan A} {sk : SecretKey}

/-- The table only has to cover the top tree. No finalization queries
or machine footprint need to be included. -/
theorem Local.moment_eq (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN =
      ENNReal.ofReal (𝔼 g : D → BitVec 256,
        blockRate BUDGET_KEYGEN ^ (compBlocks (extend D ∅ g) (d.tree sk) + 3)) := by
  let counter := blockCount (d.tree sk) 0
  have hc : footprint (liftM counter : OracleComp World Nat) ⊆ D := by
    unfold counter
    rw [footprint_blockCount]
    exact covers
  have exactCost (h : Hash) : (evalWithAnswerFn h (s.run .keygen sk)).compressions =
      evalWithAnswerFn h counter + 3 := by
    unfold counter
    rw [eval_blockCount, Nat.zero_add]
    exact (path.run fits h).2.1
  rw [s.keygenMoment_eq_direct]
  refine Eq.trans (b := expectedValue (withRandomOracle counter)
    (fun n => blockPrice BUDGET_KEYGEN (n + 3))) ?_ ?_
  · apply le_antisymm
    · apply expectedValue_oracle_le
      intro h
      rw [exactCost]
    · apply expectedValue_oracle_le
      intro h
      rw [exactCost]
  · rw [expectedValue_congr (evalSPMF_ext_iff.mp (withRandomOracle_eager counter D hc)),
      expectedValue_map]
    simp only [counter, eval_blockCount, Nat.zero_add, blockPrice_eq]
    exact table_average _ _ (fun _ => pow_nonneg (zero_le_one.trans (blockRate_one _)) _)

/-- Exact exponential threshold for the tree alone. The exponent 395260
is three below the budget. The rate still has denominator 395263. -/
theorem Local.budget_iff (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER ↔
      (𝔼 g : D → BitVec 256,
        blockRate BUDGET_KEYGEN ^ compBlocks (extend D ∅ g) (d.tree sk)) ≤
          blockRate BUDGET_KEYGEN ^ 395260 := by
  have pay : (2 : ℝ)^16 = blockRate BUDGET_KEYGEN ^ 395260 * blockRate BUDGET_KEYGEN ^ 3 := by
    rw [← pow_add, show 395260 + 3 = BUDGET_KEYGEN by decide +kernel, blockRate,
      ← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by norm_num [BUDGET_KEYGEN])]
    norm_num
  rw [path.moment_eq fits D covers, price_le_iff]
  simp only [pow_add, ← Finset.expect_mul, pay]
  exact mul_le_mul_iff_left₀ (pow_pos (lt_of_lt_of_le zero_lt_one (blockRate_one _)) _)

/-- A padded model of just the tree can supply this premise using
`moment_of_split`. Include the three final blocks in that comparison
so a bound like `SearchCost.keygen` applies without changing its exponent. -/
noncomputable def Local.costBound (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (paid : (𝔼 g : D → BitVec 256,
      blockRate BUDGET_KEYGEN ^ (compBlocks (extend D ∅ g) (d.tree sk) + 3)) ≤ (2 : ℝ)^16) :
    CostBound (s.run .keygen sk) BUDGET_KEYGEN := by
  apply CostBound.of_direct
  rw [← s.keygenMoment_eq_direct, path.moment_eq fits D covers, price_le_iff]
  exact paid

#print axioms Alias29.Contest.eval_blockCount
#print axioms Alias29.Contest.footprint_blockCount
#print axioms Alias29.Contest.price_le_iff
#print axioms Alias29.Contest.CostBound.of_direct
#print axioms Local.moment_eq
#print axioms Local.budget_iff
#print axioms Local.costBound
end Alias29.U2752.Keygen
