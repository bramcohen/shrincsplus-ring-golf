import Uniform2754ChainWarmProofTraceShadowFlow
import Alias29Rescale

namespace WarmCore.Intake.Shadow
open Token Finset Alias29.Radix
set_option exponentiation.threshold 2048

private theorem acc (f : ℕ → ℕ) (n : ℕ) : accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, sum_range_succ]

/-- A packet contains two arms of l+1 slots. The final slot of the
second arm is padding. -/
def arm (v l z j : ℕ) : ℕ :=
  if z == 1 && j == l then 0 else amount v (2*j+z)

def slotAmount (l j v : ℕ) :=
  if j ≤ l then arm v l 0 j else arm v l 1 (j-(l+1))

def width (l : ℕ) := l+1+(l+1)

private theorem packet_eq (r l v : ℕ) :
    encode r (width l) (fun j => slotAmount l j v) =
      Packet.entries v l 0 r + Packet.entries v l 1 r * r^(l+1) := by
  unfold encode width Packet.entries
  rw [sum_range_add, acc, acc, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro j hj
    simp only [slotAmount, if_pos (Nat.lt_succ_iff.mp (mem_range.mp hj)), arm,
      ite_mul, zero_mul]
  · apply sum_congr rfl
    intro j _
    simp only [slotAmount, if_neg (show ¬ l+1+j ≤ l by omega), Nat.add_sub_cancel_left,
      arm, ite_mul, zero_mul, pow_add]
    split <;> ring

/-- Unpacked cube dot product for an individual output slot. -/
def rawFee (l : ℕ) (W D : Sheet) (j : ℕ) :=
  dot l W (fun n t => slotAmount l j (D n t))

private theorem dot_pack (l : ℕ) (W D : Sheet) (r : ℕ) :
    encode r (width l) (rawFee l W D) =
      dot l W (fun n t => encode r (width l) (fun j => slotAmount l j (D n t))) := by
  simp only [encode, rawFee, dot, acc, sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]

theorem dot_join (l : ℕ) (W D : Sheet) :
    dot l W (fun n t => Packet.join (D n t) l) =
      encode large (width l) (rawFee l W D) := by
  simp only [dot_pack, packet_eq, Packet.join]

theorem dot_bound (l : ℕ) (W D : Sheet) :
    dot l W (fun n t => Packet.bound (D n t) l) =
      ∑ j ∈ range (width l), rawFee l W D j := by
  have h := dot_pack l W D 1
  simp only [packet_eq, one_pow, mul_one] at h
  simpa only [encode, one_pow, mul_one, Packet.bound] using h.symm

/-- The existing guard on the sum of all arms prevents carries, including
when the same rounding constant is added to each slot. -/
theorem fee_slot_of_bound (l : ℕ) (W D : Sheet) (hl : l ≤ 9)
    (fit : dot l W (fun n t => Packet.bound (D n t) l) + 2^500 ≤ large)
    (j : ℕ) (hj : j < width l) :
    FeeSlot l (dot l W (fun n t => Packet.join (D n t) l)) j (rawFee l W D j) := by
  constructor
  · exact fee_mask l j hl (by unfold width at hj; omega)
  rw [dot_bound] at fit
  let X := fun i => rawFee l W D i + (2^500-1)
  have hX (i : ℕ) (hi : i < width l) : X i < large := by
    have h := single_le_sum (f := rawFee l W D) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi)
    unfold X
    omega
  have hpack :
      dot l W (fun n t => Packet.join (D n t) l) + (2^500-1)*Packet.units (l+l+1) =
        encode large (width l) X := by
    rw [dot_join]
    unfold encode Packet.units X
    rw [acc, show l+l+1+1 = width l by unfold width; omega, Finset.mul_sum]
    simp only [add_mul, sum_add_distrib]
  rw [hpack]
  have he := extract large (Nat.two_pow_pos 1024) (width l) X hX j hj
  rw [field] at he
  simpa only [Bits.part, Nat.shiftRight_eq_div_pow, pow_mul, large, X] using he

theorem fee_slot_of_enough (V : Samples) (D : Cube) (l i g F G : ℕ) (hl : l ≤ 9)
    (h : Flow.enough V (fun a b c => Packet.bound (D a b c) a) l i g F G = true)
    (j : ℕ) (hj : j < width l) :
    FeeSlot l (dot l (entries V l i g F G) (fun n t => Packet.join (D l n t) l))
      j (rawFee l (entries V l i g F G) (D l) j) := by
  exact fee_slot_of_bound l _ (D l) hl (of_decide_eq_true h) j hj

#print axioms dot_join
#print axioms dot_bound
#print axioms fee_slot_of_enough
end WarmCore.Intake.Shadow
