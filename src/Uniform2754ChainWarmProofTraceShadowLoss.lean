import Uniform2754ChainWarmProofTraceShadowReject
import Uniform2754ChainWarmProofTraceShadowStream

namespace WarmCore.Intake.Shadow.Stream
open Token Finset

set_option exponentiation.threshold 2048
variable {S : Stream} {D : ℕ → Cube}

/-- The raw fee digit before applying the late cutoff. -/
def unpaid (S : Stream) (D : ℕ → Cube) (n : ℕ) (z : Cell) :=
  z.get (WarmCore.Intake.read (Flow.price (S.samples n) (joined (D n))))

def rejected (S : Stream) (D : ℕ → Cube) (n : ℕ) (z : Cell) :=
  if z.k+z.i ≤ 9 ∧ (z.i < z.F ∨ z.get (S.W (n+1)) = 0)
  then unpaid S D n z else 0

theorem Checked.unpaid_le (H : S.Checked D) {n : ℕ} (hn : n < 6) (z : Cell)
    (hv : InLoad S.q z.k z.i z.g z.c z.F z.G z.C) (hk : z.k+z.i ≤ 9) :
    (unpaid S D n z : ℚ) ≤ (cubeAt D n z).eval (S.sampleAt n) + 1 := by
  rw [cube_eq D hn z hv]
  unfold unpaid Cell.get WarmCore.Intake.read Flow.price
  rw [Flow.memo_eq]
  exact fee_upper (fee_slot_of_enough _ (D n) _ _ _ _ _ hk
    (H.enough n hn _ _ _ _ _ hv.1 hk) z.index z.index_lt)

private theorem acc_zero (n : ℕ) : accumulate (fun _ => 0) n = 0 := by
  induction n <;> simp_all [accumulate]

private theorem raw_padding (k : ℕ) (W B : Sheet) :
    rawFee k W B (k+1+k) = 0 := by
  simp only [rawFee, dot, slotAmount, if_neg (show ¬ k+1+k ≤ k by omega),
    Nat.add_sub_cancel_left, arm, beq_self_eq_true, Bool.and_self, if_true,
    mul_zero, acc_zero]

private theorem zero_digit {l data j : ℕ} (h : FeeSlot l data j 0) :
    Bits.part 1024 (Packet.fee l data) j = 0 := by
  unfold Packet.fee
  dsimp only
  rw [Bits.fixed _ _ _ _ _ h.mask, h.digit]
  decide +kernel

/-- The ineligible first flag is precisely the padded final slot of arm one.
It adds no rejected mass, even when the threshold is zero. -/
theorem Checked.ineligible (H : S.Checked D) {n : ℕ} (hn : n < 6) (z : Cell)
    (hv : InLoad S.q z.k z.i z.g z.c z.F z.G z.C) (he : z.i < z.F) :
    rejected S D n z = 0 := by
  unfold rejected
  split
  next h =>
    have hh := fee_slot_of_enough (S.samples n) (D n) _ _ _ _ _ h.1
      (H.enough n hn _ _ _ _ _ hv.1 h.1) z.index z.index_lt
    have hi : z.i = 0 := by have := hv.2; omega
    have hf : z.F = 1 := by have := hv.2; omega
    have hi' : z.index = z.k+1+z.k := by simp [Cell.index, hi, hf]
    rw [hi', hi, Nat.add_zero, raw_padding] at hh
    unfold unpaid Cell.get WarmCore.Intake.read Flow.price
    rw [Flow.memo_eq]
    simp only [hi, Nat.add_zero, hf, if_true]
    exact zero_digit hh
  · rfl

#print axioms Checked.ineligible

theorem Checked.loss_le (H : S.Checked D) {n : ℕ} (hn : n < 6) (z : Cell)
    (he : z.F ≤ z.i) : rejected S D n z ≤ S.late := by
  unfold rejected
  split
  next h =>
    have h0 := h.2.resolve_left (not_lt.mpr he)
    rw [H.step n hn z, if_neg (not_lt.mpr h.1)] at h0
    change (if unpaid S D n z < S.late then 0 else unpaid S D n z) = 0 at h0
    split at h0 <;> omega
  · omega

theorem Checked.reject_group (H : S.Checked D) {N n : ℕ} (hq : S.q ≤ N)
    (hn : n < 6) (hL : 1 < (S.late : ℚ)) {a : ℚ} (ha : inflation S.late ≤ a)
    (I : Finset Cell) (hv : ∀ z ∈ I, InLoad S.q z.k z.i z.g z.c z.F z.G z.C)
    (he : ∀ z ∈ I, z.F ≤ z.i) (upper : ℚ)
    (hu : ∑ z ∈ I, idealRun (machineRow N S.ratio H.one_le D) S.q
      (fun x => evalK N S.p S.q x.size (S.seed x)) (n+1) z ≤ upper) :
    ∑ z ∈ I, (rejected S D n z : ℚ) ≤
      min ((I.card : ℚ) * S.late) (a ^ (2*n+2) * upper + I.card) := by
  refine (H.rounded hq).reject_bound hL ha (S.start_nonneg N) n I
    (fun z => rejected S D n z) upper ?_ ?_ hu
  · intro z hz
    exact Nat.cast_le.mpr (H.loss_le hn z (he z hz))
  intro z hz
  change (rejected S D n z : ℚ) ≤ (cubeAt D n z).eval (S.sampleAt n) + 1
  unfold rejected
  split
  next h => exact H.unpaid_le hn z (hv z hz) h.1
  · rw [Nat.cast_zero]
    exact add_nonneg (sum_nonneg fun j _ =>
      mul_nonneg (S.sampleAt_nonneg _ _) ((cubeAt D n z).pos j)) zero_le_one

#print axioms Checked.reject_group
end WarmCore.Intake.Shadow.Stream
