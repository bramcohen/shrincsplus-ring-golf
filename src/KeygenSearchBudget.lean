import KeygenTreeMoment
import Alt131
import VerificationStages
import Uniform2752ScreenCensus
import KeygenSearchCharge
import KeygenSearchPrice

/-! Section 3.3. Compare the two keygen cost models and take a
search price to the official budget. The 2,752 scenario keeps the
old PRF charge. Its prefix and search prices still have to be justified
for a concrete tree. All allowances count compression blocks. -/

namespace Alias29.U2752.Keygen
open ShrincsGolf Alias29.Contest OracleComp
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open Uniform2752.Top
open scoped BigOperators
set_option autoImplicit false

namespace Search

/-- The earlier `SearchCost.keygen` in Alias29Concrete subtracts the nonroot
nodes before adding `topQ 7`. The search count includes them. -/
def oldNodes := 2 * Cycles.tips 3 - 2
def oldPrefix := Alt131.tree 3 - oldNodes

/-- The new scan has 411 binary joins and 412 leaves. Use the actual
clipped widths for full chains and the single-call HT3 leaf of the
candidate plan. Keeping the PRF formula is a modeling choice. -/
def leaves := Fintype.card Site + 1
def chain := ∑ j, ((Uniform2752.CountScreen.layer 3).widths j - 1)
def prefixCost := leaves * (chain + VerifyPlan.candidate.leaf 3) + Alt131.prf leaves

theorem profiles :
    Alt131.N 3 = 412 ∧ Cycles.tips 3 = 206 ∧ oldNodes = 410 ∧
    Alt131.tree 3 = 382369 ∧ oldPrefix = 381959 ∧
    oldPrefix + (oldNodes + 12511) + 3 = 394883 ∧
    leaves = 412 ∧ 2*leaves - 2 = 822 ∧ chain = 923 ∧
    VerifyPlan.candidate.leaf 3 = 1 ∧ Alt131.prf leaves = 447 ∧ prefixCost = 381135 :=
  by decide +kernel

/-- Compare *premiums* over the nonroot nodes. Keeping the old premium
plus an increment of 559 as in the archived pilot would leave 233.
Exactly 17 would instead require an increment of 775 in this model. -/
theorem premium_iff (increment spare : Nat) :
    prefixCost + ((2*leaves - 2) + 12511 + increment) + 3 + spare = BUDGET_KEYGEN ↔
      increment + spare = 792 := by
  rw [show prefixCost = 381135 by decide +kernel, show leaves = 412 by decide +kernel]
  unfold BUDGET_KEYGEN
  omega

/-- A fixed surcharge on the tree, paid even on a miss. The search
exponent includes all of the nonroot nodes. -/
def Permit (fixed extra r : Nat) : Prop :=
  ∃ n, fixed + extra + n + 3 ≤ BUDGET_KEYGEN ∧ Fits n r

theorem earlier_extra (extra : Nat) : Permit oldPrefix extra earlier ↔ extra ≤ 380 := by
  unfold Permit
  simp only [old_iff, show oldPrefix = 381959 by decide +kernel, BUDGET_KEYGEN]
  constructor
  · rintro ⟨n, h, h'⟩
    omega
  · intro le
    exact ⟨12921, by omega, le_rfl⟩

theorem scenario (extra r : Nat) :
    Permit prefixCost extra r ↔ extra ≤ 14125 ∧ Fits (14125 - extra) r := by
  unfold Permit BUDGET_KEYGEN
  rw [show prefixCost = 381135 by decide +kernel]
  constructor
  · rintro ⟨n, le, fit⟩
    exact ⟨by omega, fit.trans (pow_le_pow_right₀ (blockRate_one _) (by omega))⟩
  · rintro ⟨le, fit⟩
    exact ⟨_, by omega, fit⟩

theorem extra_zero (r : Nat) : Permit prefixCost 0 r ↔ r ≤ 27418267201808258587 := by
  simp only [scenario, Nat.sub_zero, at_limit, true_and, Nat.zero_le]

theorem extra_seventeen (r : Nat) : Permit prefixCost 17 r ↔ r ≤ 27405192113392685956 := by
  rw [scenario, and_iff_right (by decide)]
  exact with_seventeen r

/-- Characterize the price numerators for which this test buys 17
whole extra blocks but not 18. No candidate price is assumed. -/
theorem exactly_seventeen (r : Nat) :
    Permit prefixCost 17 r ∧ ¬ Permit prefixCost 18 r ↔
      27404423184749043829 ≤ r ∧ r ≤ 27405192113392685956 := by
  rw [scenario, scenario, and_iff_right (by decide : 17 ≤ 14125),
    and_iff_right (by decide : 18 ≤ 14125)]
  exact only_seventeen r

/-- The exact table target in `KeyEvidence.cost` from Assembly2752.
Only the lazy contribution on the good draws is needed as a price
input. Padding the table before the split preserves its marginal. -/
theorem tree_cost {X Pad Ω : Type} [Fintype X] [Fintype Pad] [Nonempty Pad] [Fintype Ω]
    {fixed extra r : Nat} (cost : X → Nat) (split : X × Pad ≃ Ω)
    (x : ∀ i : Site, Draw Ω i) (early : Ω → Nat) (good : Ω → Prop)
    (usual : ∀ ω, good ω → cost (split.symm ω).1 ≤ fixed + extra + early ω)
    (rare : ∀ ω, ¬ good ω → Exceptional x ω)
    (cap : ∀ ω, ¬ good ω → cost (split.symm ω).1 ≤ fixed + extra + twoPass)
    (price : lazyPrice good early ≤ (r : ℝ) / 2^64) (gate : Permit fixed extra r) :
    (𝔼 g, blockRate BUDGET_KEYGEN ^ cost g) ≤ blockRate BUDGET_KEYGEN ^ 395260 := by
  obtain ⟨n, room, fit⟩ := gate
  let rest (ω : Ω) := cost (split.symm ω).1 - (fixed + extra)
  have h := charge x rest early good
    (fun ω h => Nat.sub_le_iff_le_add'.mpr (usual ω h)) rare
    (fun ω h => Nat.sub_le_iff_le_add'.mpr (cap ω h))
  have z := blockRate_one BUDGET_KEYGEN
  have eq : (𝔼 g, blockRate BUDGET_KEYGEN ^ cost g) =
      𝔼 ω, blockRate BUDGET_KEYGEN ^ cost (split.symm ω).1 := by
    rw [Fintype.expect_equiv split.symm _
      (fun p => blockRate BUDGET_KEYGEN ^ cost p.1) (fun _ => rfl),
      ← Finset.univ_product_univ, Finset.expect_product]
    simp
  rw [eq]
  calc
    _ ≤ 𝔼 ω, blockRate BUDGET_KEYGEN ^ (fixed + extra + rest ω) := by
      apply Finset.expect_le_expect
      intro ω _
      exact pow_le_pow_right₀ z (by unfold rest; omega)
    _ ≤ blockRate BUDGET_KEYGEN ^ (fixed + extra) * blockRate BUDGET_KEYGEN ^ n := by
      simp only [pow_add, ← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (h.trans ((add_le_add price le_rfl).trans fit))
        (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ z (by unfold BUDGET_KEYGEN at room; omega)

end Search

/-- Give a price for the early scan and pay for the other cases using
the fresh HT3 draws. The split may pad the real table. Both cost
comparisons must cover all blocks of the actual tree on their branch,
including repeated reads and any extra blocks in multi-block calls.
The three calls after the tree are paid separately even on fallback. -/
theorem Local.search_budget {A Pad Ω : Type} [Fintype Pad] [Nonempty Pad] [Fintype Ω]
    {s : Submission} {b : Budget} {d : Plan A} {sk : SecretKey} {fixed extra r : Nat}
    (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (split : (D → BitVec 256) × Pad ≃ Ω) (x : ∀ i : Site, Draw Ω i)
    (early : Ω → Nat) (good : Ω → Prop)
    (usual : ∀ ω, good ω →
      compBlocks (extend D ∅ (split.symm ω).1) (d.tree sk) ≤ fixed + extra + early ω)
    (rare : ∀ ω, ¬ good ω → Exceptional x ω)
    (cap : ∀ ω, ¬ good ω →
      compBlocks (extend D ∅ (split.symm ω).1) (d.tree sk) ≤ fixed + extra + twoPass)
    (price : lazyPrice good early ≤ (r : ℝ) / 2^64) (gate : Search.Permit fixed extra r) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  rw [path.budget_iff fits D covers]
  exact Search.tree_cost _ split x early good usual rare cap price gate

#print axioms Search.tree_cost
#print axioms Search.profiles
#print axioms Search.earlier_extra
#print axioms Search.exactly_seventeen
#print axioms Local.search_budget
end Alias29.U2752.Keygen
