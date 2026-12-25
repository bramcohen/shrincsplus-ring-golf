import PaidAbsolutePrices
import KeygenTreeMoment

/-! Section 3.3. A setup scenario for the 2,752 profile. Compare
entry and both exhaustion exits to a variable cost with the keygen
moment bound plus one seed block. The comparison is a hypothesis. -/

namespace Alias29.SignRetry.PaidLoop
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def room : Nat := BUDGET_SIGN - (BUDGET_KEYGEN + 1)
def value2752 : ℝ := blockRate BUDGET_SIGN ^ room

/-- At the lower signing rate the keygen bound buys the exponent
`BUDGET_KEYGEN`. A weighted AM-GM argument avoids any pointwise
cap on keygen cost. Setup and the continuation may share a table. -/
theorem initial_of_keygen {X : Type} [Fintype X] [Nonempty X] (setup cost : X → Nat)
    (cover : ∀ x, setup x ≤ cost x + 1)
    (paid : (𝔼 x, blockRate BUDGET_KEYGEN ^ cost x) ≤ (2 : ℝ)^16) :
    (𝔼 x, blockRate BUDGET_SIGN ^ setup x * value2752) ≤ (2 : ℝ)^16 := by
  let t := (BUDGET_KEYGEN : ℝ) / BUDGET_SIGN
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 ≤ 1 - t := by norm_num [t, BUDGET_KEYGEN, BUDGET_SIGN]
  have geom (b : Nat) : blockRate BUDGET_SIGN ^ (b+1) * value2752 =
      (blockRate BUDGET_KEYGEN ^ b) ^ t * ((2 : ℝ)^16) ^ (1-t) := by
    rw [value2752, pow_succ, mul_assoc, ← pow_succ', blockRate, blockRate,
      ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num)]
    have eq : 16 / (BUDGET_KEYGEN : ℝ) * b * t = 16 / (BUDGET_SIGN : ℝ) * b := by
      unfold t BUDGET_KEYGEN BUDGET_SIGN
      push_cast
      ring
    rw [eq]
    norm_num [room, t, BUDGET_KEYGEN, BUDGET_SIGN]
  have hz := zero_le_one.trans (blockRate_one BUDGET_KEYGEN)
  calc
    _ ≤ 𝔼 x, (t * blockRate BUDGET_KEYGEN ^ cost x + (1-t) * (2 : ℝ)^16) := by
      apply Finset.expect_le_expect
      intro x _
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (blockRate_one _) (cover x))
        (show 0 ≤ value2752 from pow_nonneg (zero_le_one.trans (blockRate_one _)) room)).trans ?_
      rw [geom]
      exact Real.geom_mean_le_arith_mean2_weighted ht ht' (pow_nonneg hz _)
        (by positivity) (by ring)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
      linarith only [mul_le_mul_of_nonneg_left paid ht]

open OracleComp Alias29.U2752.Keygen
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)

/-- Apply the official keygen bound on the table used for signing.
The entry cost and exhaustion reserve together must fit under the same
top tree plus four blocks, counting the seed. This comparison also
applies to hashes on which the tree takes a fallback. -/
theorem initial_of_tree {A : Type} {s : Submission} {b : Budget} {d : Plan A} {sk : SecretKey}
    (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (setup : Message → Hash → Nat)
    (upper : ∀ m h, setup m h ≤ compBlocks h (d.tree sk) + 4)
    (paid : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER) :
    (𝔼 m, 𝔼 g : D → BitVec 256,
      blockRate BUDGET_SIGN ^ setup m (extend D ∅ g) * value2752) ≤ (2 : ℝ)^16 := by
  rw [path.moment_eq fits D covers, price_le_iff] at paid
  rw [← Fintype.expect_const (ι := Message) ((2 : ℝ)^16)]
  apply Finset.expect_le_expect
  intro m _
  exact initial_of_keygen (fun g => setup m (extend D ∅ g))
    (fun g => compBlocks (extend D ∅ g) (d.tree sk) + 3) (fun g => upper m (extend D ∅ g)) paid

#print axioms initial_of_keygen
#print axioms initial_of_tree
end
end Alias29.SignRetry.PaidLoop
