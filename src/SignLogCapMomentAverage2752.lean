import SignLogCapMomentSteps2752

/-! See docs/reduction/LogCapMoment2752.md, finite table interface. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.SignRetry.PaidLoop (room value2752)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A : Type} {s : Submission} {b : Keygen.Budget} {d : Keygen.Plan A}
    {sk : SecretKey} {D : Finset Query}

abbrev Sample (D : Finset Query) := Message × (D → BitVec 256)

def treeCost (d : Keygen.Plan A) (sk : SecretKey) (x : Sample D) :=
  compBlocks (extend D ∅ x.2) (d.tree sk)

def actual (signer : Submission) (sk : SecretKey) (x : Sample D) :=
  (evalWithAnswerFn (extend D ∅ x.2) (signer.run .sign (sk,x.1))).compressions

structure SetupTrace (signer : Submission) (sk : SecretKey) (d : Keygen.Plan A)
    (t : Trace (Sample D)) : Prop where
  setup : ∀ x, t.fee 0 x ≤ treeCost d sk x + 1
  initial : ∀ x, t.live 0 x = none ∨ t.live 0 x = some 0
  terminal : ∀ x, t.live (2^25) x = none
  dominates : ∀ x, actual signer sk x ≤ t.fee (2^25) x

theorem full_room :
    blockRate BUDGET_SIGN ^ 395260 * blockRate BUDGET_SIGN * 20324 ≤ (2 : ℝ)^16 := by
  have h := zero_le_one.trans (blockRate_one BUDGET_SIGN)
  refine (mul_le_mul_of_nonneg_left continuation_room
    (mul_nonneg (pow_nonneg h 395260) h)).trans ?_
  rw [value2752, ← pow_succ, ← pow_add]
  refine (pow_le_pow_right₀ (blockRate_one _) (show 395260+1+room ≤ BUDGET_SIGN by
    unfold room BUDGET_SIGN BUDGET_KEYGEN; decide)).trans ?_
  rw [blockRate, ← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _
    (by norm_num [BUDGET_SIGN])]
  norm_num

variable {signer : Submission} (p : Sheet) (t : Trace (Sample D))

theorem initial_quote (path : Keygen.Local s b d sk) (fit : b.bound < CYCLE_LIMIT)
    (cover : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (key : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER)
    (setup : SetupTrace signer sk d t) :
    (𝔼 x, quote p t 0 x) ≤ (2 : ℝ)^16 := by
  let r := blockRate BUDGET_SIGN
  have hr : 0 ≤ r := zero_le_one.trans (blockRate_one _)
  have avg : (𝔼 x : Sample D, r ^ treeCost d sk x) ≤ r ^ 395260 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    rw [← Fintype.expect_const (ι := Message) (r ^ 395260)]
    apply Finset.expect_le_expect
    intro m _
    exact tree_rate path fit cover key
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right avg hr) (show (0 : ℝ) ≤ 20324 by norm_num)).trans full_room)
  rw [Finset.expect_mul, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro x _
  have small : (t.live 0 x).elim (1 : ℝ) p.value ≤ 20324 := by
    rcases setup.initial x with h|h
    · rw [h]; exact (by norm_num : (1 : ℝ) ≤ 20324)
    · rw [h]; exact p.start
  have fee : r ^ t.fee 0 x ≤ r ^ treeCost d sk x * r := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (blockRate_one _) (setup.setup x)
  exact (mul_le_mul_of_nonneg_left small (pow_nonneg hr (t.fee 0 x))).trans
    (mul_le_mul_of_nonneg_right fee (by norm_num))

def average (path : Keygen.Local s b d sk) (fit : b.bound < CYCLE_LIMIT)
    (cover : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (key : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER)
    (covers : ∀ m, footprint (liftM (signer.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (setup : SetupTrace signer sk d t) (laws : StageLaws p t)
    (replay : Replay p t) (owner : OwnerCost p t) :
    AverageSign (fun m => signer.run .sign (sk,m)) where
  queries := D
  covers := covers
  count := actual signer sk
  dominates _ _ := le_rfl
  moment := by
    refine le_trans ?_ ((scans p t laws replay owner (2^25) le_rfl).trans
      (initial_quote p t path fit cover key setup))
    apply Finset.expect_le_expect
    intro x _
    rw [quote, setup.terminal]
    change _ ≤ spent t (2^25) x * 1
    rw [mul_one]
    exact pow_le_pow_right₀ (blockRate_one _) (setup.dominates x)

#print axioms full_room
#print axioms initial_quote
#print axioms average
end
end Alias29.U2752.LogCap.Price
