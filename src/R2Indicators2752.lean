import Uniform2752ReaderBucketLog

/-! See R2Indicators2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CapRowBounds (rowMod rowChildCap label120 deltaCap deltaFormula)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {l n : ℕ}

theorem old_child_le (hl : l < 4) : oldChild l ≤ rowChildCap l := by
  interval_cases l <;> decide

def oldOverflow (slot : Fin 2 → (Fin (oldChild l) ↪ Fin n)) (w : Tape n) : Prop :=
  ∃ side : Fin 2, ∃ b : Fin (rowMod l),
    257 ≤ #{t : Fin (oldChild l) | label120 (rowMod l) (w (slot side t)) = b.val}

theorem old_overflow_le (hl : l < 4) (slot : Fin 2 → (Fin (oldChild l) ↪ Fin n)) :
    ShrincsGolfCandidate.Match.pr (oldOverflow (l := l) slot) ≤ (deltaCap l : ℝ) := by
  have hm : 0 < rowMod l := by interval_cases l <;> decide
  let p : ℝ := 1 / (rowMod l : ℝ) + 1 / 2 ^ 120
  have hp : 0 ≤ p := by unfold p; positivity
  refine (CapRowBounds.bucket_overflow_iid_le hm (oldChild l) slot).trans ?_
  have power := pow_le_pow_right₀ (show 1 ≤ 1 + p by linarith) (old_child_le hl)
  calc
    2 * (rowMod l : ℝ) * (1 + p) ^ oldChild l / 2 ^ 257 ≤ 2 * (rowMod l : ℝ) * (1 + p) ^ rowChildCap l / 2 ^ 257 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left power (by positivity)) (by positivity)
    _ = (deltaFormula l : ℝ) := by
      unfold p deltaFormula
      push_cast
      simp only [add_assoc]
    _ ≤ _ := ((Rat.cast_lt (K := ℝ)).mpr (CapRowBounds.deltaFormula_lt hl)).le

def oldBucket (hl : l < 4) (slot : Fin 2 → (Fin (oldChild l) ↪ Fin n)) : Bucket l n where
  overflow := oldOverflow (l := l) slot
  bound := by
    refine (old_overflow_le hl slot).trans ?_
    interval_cases l <;> norm_num [deltaCap,allowance]

theorem stopped_hits {slot : Fin 2 → (Fin (oldChild l) ↪ Fin n)} {w : Tape n}
    (side : Fin 2) (b : Fin (rowMod l)) (seen : Finset (Fin (oldChild l)))
    (many : 257 ≤ seen.card)
    (hit : ∀ t ∈ seen, label120 (rowMod l) (w (slot side t)) = b.val) :
    oldOverflow (l := l) slot w := by
  refine ⟨side,b,many.trans (card_le_card ?_)⟩
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,hit t ht⟩

#print axioms old_child_le
#print axioms old_overflow_le
#print axioms stopped_hits
end Uniform2752.Reuse.Mask.LogRows
end
