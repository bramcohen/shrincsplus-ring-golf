import HeavyWordTotal2752
import Alias29Paths

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

open Short2755.Primary.RootGame.Alias29.Paths

def strict (z : Fin 11) (a y : Fin (radix z.val)) (i : Fin 4) :=
  decide (digitAt z.val y i.val < digitAt z.val a i.val)

def denominator (z : Fin 11) (n l : ℕ) := radix z.val * (16 * radix z.val)^n * 4096^l * l.factorial

theorem denom_pos (z : Fin 11) (n l : ℕ) : 0 < denominator z n l := by
  have := (limits z.val).1
  have hf := Nat.factorial_pos l
  unfold denominator
  positivity

def rounded (enhanced : Bool) (x : ℚ) : ℚ :=
  if enhanced then (⌈x * 2^320⌉ : ℤ) / (2^320 : ℚ) else x

theorem rounded_le (enhanced : Bool) (x : ℚ) : x ≤ rounded enhanced x := by
  unfold rounded
  split
  · exact (le_div_iff₀ (by positivity : (0:ℚ) < 2^320)).mpr (Int.le_ceil _)
  exact le_rfl

theorem rounded_lt (enhanced : Bool) (x : ℚ) :
    rounded enhanced x < x + 1 / 2^320 := by
  unfold rounded
  split
  · have a : (0:ℚ) < 2^320 := by positivity
    rw [div_lt_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne']
    exact Int.ceil_lt_add_one _
  exact lt_add_of_pos_right _ (by positivity)

variable {L : Type} [Fintype L] (z : Fin 11) (S : L → Finset (Fin 5)) (l : ℕ)

def wordPrice (enhanced : Bool) (h : ℕ) (M : Mask) :=
  rounded enhanced ((exactWords (strict z) S h M : ℚ) / denominator z (Fintype.card L) l)

theorem word_nn (enhanced : Bool) (h : ℕ) (M : Mask) :
    0 ≤ wordPrice z S l enhanced h M :=
  le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (rounded_le _ _)

theorem word_bound (enhanced : Bool) (b : Word) (h : ℕ) (M : Mask) :
    (physicalWords (strict z) S b h M : ℚ) / denominator z (Fintype.card L) l ≤
      wordPrice z S l enhanced h M := by
  rw [wordPrice,exact_eq (strict z) S b]
  exact rounded_le _ _

#print axioms denom_pos
#print axioms rounded_le
#print axioms rounded_lt
#print axioms word_nn
#print axioms word_bound
end Words
end
end Uniform2752.Heavy.Middle
