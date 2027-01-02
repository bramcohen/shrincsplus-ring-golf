import SignLogCapMomentSharedTables2752

/-! The installed shared replay allowance. See docs/reduction/SharedReplaySheet2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open Uniform2752.Digest (Mark acceptance)
open Uniform2752.PhysSheet (mStrat mStrat_nonneg)
open Uniform2752.SignSheet15
  (S256 S256_pos accept2752 blockRate_pow_le_priceQ hardPrice max_widthPrice_le_six_fifths nextValAt paidScale
   powerNat powerQ powerQ_nonneg priceQ quotes15 rate15 repeatsAt sharedAt sharedMass
   stageA stageF widthBlocks widthPrice y0At y1At y2At)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

private def ownerSlope (j : Level) : ℚ :=
  ownerCoeffA0Q * priceQ 154 + ownerCoeffF0Q * nextValAt quotes15 j

private def sharedSlopeQ (j : Level) : Fin 3 → ℚ
  | ⟨0, _⟩ => ownerSlope j
  | ⟨1, _⟩ => stageA 1 * ownerSlope j
  | ⟨2, _⟩ => stageA 2 * (stageA 1 * ownerSlope j)

private def sharedOffsetQ (j : Level) : Fin 3 → ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => stageF 1 * nextValAt quotes15 j
  | ⟨2, _⟩ => stageA 2 * (stageF 1 * nextValAt quotes15 j) +
      stageF 2 * nextValAt quotes15 j

def sharedSlope (j : Level) (s : Fin 3) : ℝ := (sharedSlopeQ j s : ℝ)
def sharedOffset (j : Level) (s : Fin 3) : ℝ := (sharedOffsetQ j s : ℝ)

def sharedWidthCap : ℝ := (6 / 5 : ℝ) * (widthPrice : ℝ)

theorem sharedSlope_nonneg (j : Level) (s : Fin 3) : 0 ≤ sharedSlope j s := by
  have hA0 : 0 ≤ ownerCoeffA0Q := by decide +kernel
  have hF0 : 0 ≤ ownerCoeffF0Q := by decide +kernel
  have hA1 : 0 ≤ stageA 1 := by decide +kernel
  have hA2 : 0 ≤ stageA 2 := by decide +kernel
  have hV : 0 ≤ nextValAt quotes15 j := by
    unfold nextValAt
    split <;> positivity
  have hT : 0 ≤ priceQ 154 := powerQ_nonneg _ _ _
  have howner : 0 ≤ ownerSlope j := by unfold ownerSlope; positivity
  have h : 0 ≤ sharedSlopeQ j s := by
    fin_cases s <;> simp only [sharedSlopeQ] <;> positivity
  exact_mod_cast h

theorem sharedOffset_nonneg (j : Level) (s : Fin 3) : 0 ≤ sharedOffset j s := by
  have hA2 : 0 ≤ stageA 2 := by decide +kernel
  have hF1 : 0 ≤ stageF 1 := by decide +kernel
  have hF2 : 0 ≤ stageF 2 := by decide +kernel
  have hV : 0 ≤ nextValAt quotes15 j := by
    unfold nextValAt
    split <;> positivity
  have h : 0 ≤ sharedOffsetQ j s := by
    fin_cases s <;> simp only [sharedOffsetQ] <;> positivity
  exact_mod_cast h

private theorem widthPrice_nonneg : 0 ≤ widthPrice := by decide +kernel

theorem sharedWidthCap_nonneg : 0 ≤ sharedWidthCap := by
  have h : (0 : ℝ) ≤ (widthPrice : ℝ) := by exact_mod_cast widthPrice_nonneg
  unfold sharedWidthCap
  positivity

theorem zWidth_le_sharedWidthCap (w : Width) : zWidth w ≤ sharedWidthCap := by
  have h : priceQ (widthBlocks (widthIndex w)) ≤ (6 / 5 : ℚ) * widthPrice := by
    linarith [max_widthPrice_le_six_fifths (widthIndex w)]
  unfold zWidth sharedWidthCap
  exact_mod_cast h

private def hardPrefixQ : Fin 3 → ℚ
  | ⟨0, _⟩ => hardPrice 1 * hardPrice 2 * hardPrice 3
  | ⟨1, _⟩ => hardPrice 2 * hardPrice 3
  | ⟨2, _⟩ => hardPrice 3

private theorem sharedPrefixPrice_le_hardPrefix (s : Fin 3) :
    sharedPrefixPrice s ≤ (hardPrefixQ s : ℝ) := by
  let R := blockRate BUDGET_SIGN
  have hR : 0 ≤ R := zero_le_one.trans (blockRate_one _)
  have h1 : R ^ hardBlocksHT 0 ≤ (hardPrice 1 : ℝ) :=
    blockRate_pow_le_priceQ (by change 1870411 < 2 ^ 33; decide)
  have h2 : R ^ hardBlocksHT 1 ≤ (hardPrice 2 : ℝ) :=
    blockRate_pow_le_priceQ (by change 2210765 < 2 ^ 33; decide)
  have h3 : R ^ hardBlocksHT 2 ≤ (hardPrice 3 : ℝ) :=
    blockRate_pow_le_priceQ (by change 2100739 < 2 ^ 33; decide)
  have hH1 := (pow_nonneg hR (hardBlocksHT 0)).trans h1
  have hH2 := (pow_nonneg hR (hardBlocksHT 1)).trans h2
  obtain ⟨p0, p1, p2⟩ := sharedPrefixPrice_eq_prod
  fin_cases s
  · change sharedPrefixPrice 0 ≤ (hardPrefixQ 0 : ℝ)
    rw [p0]
    unfold hardPrefixQ
    push_cast
    exact mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hR _) hH1) h3
      (pow_nonneg hR _) (mul_nonneg hH1 hH2)
  · change sharedPrefixPrice 1 ≤ (hardPrefixQ 1 : ℝ)
    rw [p1]
    unfold hardPrefixQ
    push_cast
    exact mul_le_mul h2 h3 (pow_nonneg hR _) hH2
  · change sharedPrefixPrice 2 ≤ (hardPrefixQ 2 : ℝ)
    rw [p2]
    exact h3

private def meanTailQ (j : Level) : Fin 3 → ℚ
  | ⟨0, _⟩ => y0At 154 (nextValAt quotes15 j)
  | ⟨1, _⟩ => y1At 154 (nextValAt quotes15 j)
  | ⟨2, _⟩ => y2At 154 (nextValAt quotes15 j)

private theorem shared_mean (j : Level) (s : Fin 3) :
    sharedSlope j s * (widthPrice : ℝ) + sharedOffset j s = (meanTailQ j s : ℝ) := by
  have h : sharedSlopeQ j s * widthPrice + sharedOffsetQ j s = meanTailQ j s := by
    fin_cases s <;>
      simp only [sharedSlopeQ, sharedOffsetQ, meanTailQ, ownerSlope, y2At, y1At, y0At,
        stageA_zero_eq, stageF_zero_eq] <;> ring
  unfold sharedSlope sharedOffset
  exact_mod_cast h

private theorem mass_eq (s : Fin 3) : mStrat s.val = sharedMass s := by
  fin_cases s <;> norm_num [mStrat, sharedMass]

private theorem shared_sum_eq (j : Level) :
    (∑ s : Fin 3, (mStrat s.val : ℝ) * (meanTailQ j s : ℝ) * (hardPrefixQ s : ℝ)) =
      (repeatsAt 154 (nextValAt quotes15 j) : ℝ) := by
  rw [Fin.sum_univ_three]
  simp only [mass_eq, meanTailQ, hardPrefixQ, repeatsAt]
  push_cast
  ring

private theorem priceQ_zero : priceQ 0 = 1 := by
  have hz : (S256 : ℚ) ≠ 0 := by exact_mod_cast S256_pos.ne'
  simp [priceQ, powerQ, powerNat, hz]

/-- The scalar of the installed shared replay, at every paid level. -/
theorem sheet15Flow_shared_bound (j : Level) :
    (rate15 : ℝ) * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
      ∑ s : Fin 3, (mStrat s.val : ℝ) *
        (sharedSlope j s * (widthPrice : ℝ) + sharedOffset j s) * sharedPrefixPrice s) ≤
      sheet15Flow.shared j := by
  have hW : (0 : ℝ) ≤ (widthPrice : ℝ) := by exact_mod_cast widthPrice_nonneg
  have hsum :
      (∑ s : Fin 3, (mStrat s.val : ℝ) *
        (sharedSlope j s * (widthPrice : ℝ) + sharedOffset j s) * sharedPrefixPrice s) ≤
      (repeatsAt 154 (nextValAt quotes15 j) : ℝ) := by
    rw [← shared_sum_eq j]
    apply sum_le_sum
    intro s _
    rw [← shared_mean j s]
    have hm : (0 : ℝ) ≤ (mStrat s.val : ℝ) := by exact_mod_cast mStrat_nonneg s.val
    have ht := add_nonneg (mul_nonneg (sharedSlope_nonneg j s) hW) (sharedOffset_nonneg j s)
    exact mul_le_mul_of_nonneg_left (sharedPrefixPrice_le_hardPrefix s) (mul_nonneg hm ht)
  have hrate : (0 : ℝ) ≤ (rate15 : ℝ) := by
    have h : 0 ≤ rate15 := by unfold rate15; positivity
    exact_mod_cast h
  have hacc : (0 : ℝ) ≤ (acceptance : ℝ) := by
    have h : 0 ≤ accept2752 := by unfold accept2752; positivity
    rw [acceptance_eq_accept2752]
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
    (mul_nonneg hrate hacc)).trans_eq ?_
  change (rate15 : ℝ) * (acceptance : ℝ) *
      ((6 * (j.val : ℝ) / 5) * (repeatsAt 154 (nextValAt quotes15 j) : ℝ)) =
    (sharedAt 154 0 quotes15 j : ℝ)
  rw [acceptance_eq_accept2752]
  unfold sharedAt paidScale
  rw [priceQ_zero, mul_one]
  push_cast
  rfl


private def sharedStageIndex (s : Fin 3) (n : ℕ) : Fin 4 :=
  ⟨s.val - n, (Nat.sub_le _ _).trans_lt (s.isLt.trans (by decide))⟩

/-- Success multipliers for the remaining HT stages, then Owner. -/
def sharedBackA (s : Fin 3) (n : ℕ) : ℝ :=
  if n < s.val then (stageA (sharedStageIndex s n) : ℝ)
  else sharedWidthCap * (ownerCoeffA0Q : ℝ)

/-- Failure multipliers for the remaining HT stages, then Owner. -/
def sharedBackF (s : Fin 3) (n : ℕ) : ℝ :=
  if n < s.val then (stageF (sharedStageIndex s n) : ℝ)
  else sharedWidthCap * (ownerCoeffF0Q : ℝ)

theorem sharedBackA_nonneg (s : Fin 3) (n : ℕ) : 0 ≤ sharedBackA s n := by
  unfold sharedBackA
  split
  · have h : ∀ k : Fin 4, 0 ≤ stageA k := by decide +kernel
    exact_mod_cast h (sharedStageIndex s n)
  · have h : 0 ≤ ownerCoeffA0Q := by decide +kernel
    exact mul_nonneg sharedWidthCap_nonneg (by exact_mod_cast h)

theorem sharedBackF_nonneg (s : Fin 3) (n : ℕ) : 0 ≤ sharedBackF s n := by
  unfold sharedBackF
  split
  · have h : ∀ k : Fin 4, 0 ≤ stageF k := by decide +kernel
    exact_mod_cast h (sharedStageIndex s n)
  · have h : 0 ≤ ownerCoeffF0Q := by decide +kernel
    exact mul_nonneg sharedWidthCap_nonneg (by exact_mod_cast h)

/-- The backward stage chain has the installed affine value at the width cap. -/
theorem sharedBack_eq_aff (j : Level) (s : Fin 3) :
    Chain.back (s.val + 1) (sharedBackA s) (sharedBackF s)
      (nextValAt quotes15 j : ℝ) (priceQ 154 : ℝ) 0 =
    sharedSlope j s * sharedWidthCap + sharedOffset j s := by
  fin_cases s
  · change Chain.back 1 (sharedBackA 0) (sharedBackF 0) _ _ 0 = _
    rw [Chain.back_lt (by decide : 0 < 1), Chain.back_ge (by decide : ¬ 1 < 1)]
    simp [sharedBackA, sharedBackF, sharedSlope, sharedSlopeQ, sharedOffset, sharedOffsetQ, ownerSlope]
    push_cast
    ring
  · change Chain.back 2 (sharedBackA 1) (sharedBackF 1) _ _ 0 = _
    rw [Chain.back_lt (by decide : 0 < 2), Chain.back_lt (by decide : 1 < 2),
      Chain.back_ge (by decide : ¬ 2 < 2)]
    simp [sharedBackA, sharedBackF, sharedStageIndex, sharedSlope, sharedSlopeQ,
      sharedOffset, sharedOffsetQ, ownerSlope]
    push_cast
    ring
  · change Chain.back 3 (sharedBackA 2) (sharedBackF 2) _ _ 0 = _
    rw [Chain.back_lt (by decide : 0 < 3), Chain.back_lt (by decide : 1 < 3),
      Chain.back_lt (by decide : 2 < 3), Chain.back_ge (by decide : ¬ 3 < 3)]
    simp [sharedBackA, sharedBackF, sharedStageIndex, sharedSlope, sharedSlopeQ,
      sharedOffset, sharedOffsetQ, ownerSlope]
    push_cast
    ring


namespace FreshCut

variable {D : Finset Query} (sk : SecretKey) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)

/-- Install the shared sheet coefficients using the remaining conditional tail estimates. -/
def SharedInputs.ofSheet (i : ℕ) (j : Level)
    (tails : ∀ c (s : Fin 3), (∃ g,
      kap sk (Top.root Top.scanFull sk) m tree0 mark0 i g = c ∧
        (onTables sk tree0 mark0 m).live i g = some j) →
      TailEstimates sk m tree0 mark0 i j c s
        (sharedSlope j s * sharedWidthCap + sharedOffset j s)) :
    SharedInputs sk m tree0 mark0 i j where
  slope := sharedSlope j
  offset := sharedOffset j
  cap := fun _ => sharedWidthCap
  mean := fun _ => (widthPrice : ℝ)
  hs := sharedSlope_nonneg j
  hu := sharedOffset_nonneg j
  hz := fun _ => le_rfl
  hy := fun s => add_nonneg (mul_nonneg (sharedSlope_nonneg j s) sharedWidthCap_nonneg)
    (sharedOffset_nonneg j s)
  scalar := sheet15Flow_shared_bound j
  tails := tails

#print axioms sharedSlope_nonneg
#print axioms sharedOffset_nonneg
#print axioms sharedWidthCap_nonneg
#print axioms zWidth_le_sharedWidthCap
#print axioms sheet15Flow_shared_bound
#print axioms sharedBackA_nonneg
#print axioms sharedBackF_nonneg
#print axioms sharedBack_eq_aff
#print axioms SharedInputs.ofSheet

end FreshCut
end
end Alias29.U2752.LogCap.Price
