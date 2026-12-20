import Uniform2754CarrierSlotSortedPoly

/-! Read one requested slot fee from the packed integer. Degree
collisions are harmless because all the visiting prices are nonnegative. -/
namespace Uniform2754.CarrierSlot
open Polynomial IncompleteKronecker
noncomputable section
set_option maxHeartbeats 1900000

def divisor (r : ℕ) (i : Index) := r.factorial * base^3 * 512^i.2.2

theorem divisor_pos (r : ℕ) (i : Index) : 0 < divisor r i := by
  unfold divisor base
  positivity

theorem entry_weight (x : Entry) (r : ℕ) :
    (entryView r).weight x = x.price * (divisor r (counts x) : ℚ) := by
  simp only [entryView,Entry.price,units,divisor,counts,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem fee_le_digit (x : Entry) (r : ℕ) (i : Index) (nn : 0 ≤ x.price) :
    (if counts x = i then x.price else 0) * (divisor r i : ℚ) ≤
      digit (entryView r) (pos i) x := by
  have eq : (entryView r).degree x = pos (counts x) := rfl
  rw [digit,eq,entry_weight]
  by_cases h : counts x = i
  · simp [h]
  rw [if_neg h,zero_mul]
  split
  · exact mul_nonneg nn (Nat.cast_nonneg _)
  · exact le_rfl

theorem menu_coeff {u : Rule} {t : ℕ → Ticks} (matchRate : Matches u t) (ok : Bounded u)
    (r g : ℕ) (i : Index) :
    amount counts Entry.price (menu u r g) i * (divisor r i : ℚ) ≤
      ((menuPoly u t r g).coeff (pos i) : ℚ) := by
  refine le_trans ?_ (menu_le matchRate ok r g (pos i))
  rw [amount,← List.sum_map_mul_right]
  exact List.sum_le_sum fun x hx => fee_le_digit x r i (menu_nn ok.valid r g x hx)

def read (B z : ℕ) (i : Index) := z / B^pos i % B

theorem decoded {u : Rule} {t : ℕ → Ticks} (matchRate : Matches u t) (ok : Bounded u)
    (r g B : ℕ) (i : Index) (cap : ℕ)
    (room : (menuPoly u t r g).eval 1 < B)
    (paid : read B ((menuPoly u t r g).eval B) i * 2^52 ≤ cap * divisor r i) :
    amount counts Entry.price (menu u r g) i * 2^52 ≤ (cap : ℚ) := by
  rw [read,kron_decode _ _ room] at paid
  have posD : 0 < (divisor r i : ℚ) := Nat.cast_pos.mpr (divisor_pos _ _)
  apply le_of_mul_le_mul_right _ posD
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (menu_coeff matchRate ok r g i)
    (by positivity : (0:ℚ) ≤ 2^52)).trans ?_
  exact_mod_cast paid

#print axioms decoded
end
end Uniform2754.CarrierSlot
