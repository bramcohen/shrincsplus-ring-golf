import Uniform2754ChainWarmProofTraceShadowAge
import Uniform2754ChainWarmProofTraceFlow

namespace WarmCore.Intake.Shadow
open Token
set_option exponentiation.threshold 1024

theorem start_gap (r : ℕ → ℕ → ℕ → ℕ) (u q early late k i g c F G C : ℕ) :
    Gap late (Flow.start r u q early late k i g c F G C : ℚ) := by
  unfold Flow.start
  split
  · left; simp
  dsimp only
  split
  · left; simp
  next h =>
    right
    exact Nat.cast_le.mpr (le_of_not_gt fun hlt => h (by simp [hlt]))

theorem trim_gap (late : ℕ) (R : Bank) (k i g c F G C : ℕ) :
    Gap late (Flow.trim late R k i g c F G C : ℚ) := by
  unfold Flow.trim
  dsimp only
  split
  · left; simp
  next h => exact Or.inr (Nat.cast_le.mpr (le_of_not_gt h))

private theorem choose_eq (n k : ℕ) : comb n k = n.choose k := by
  induction k with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel]
    omega

def rootDigit (r : ℕ → ℕ → ℕ → ℕ) (k i g c F G C : ℕ) : ℚ :=
  if g != 0 || c != 0 || G != 0 || C != 0 || k+i == 0 then 0 else
    (r (k+i) k F : ℚ) * 2^192 / 2^500

theorem start_upper (r : ℕ → ℕ → ℕ → ℕ) (N u q early late k i g c F G C : ℕ)
    (hu : 1 < u) :
    (Flow.start r u q early late k i g c F G C : ℚ) ≤
      evalK N (((u : ℚ)-1)/u) q (k+i+g+c)
        (rootK u (k+i+g+c) (rootDigit r k i g c F G C)) + 1 := by
  rw [eval_rootK _ _ _ _ hu]
  unfold Flow.start rootDigit
  split
  · simp
  next h =>
    simp at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, _⟩ := h
    dsimp only
    have hbound := ceil_div_upper (comb q (k+i) * (u-1)^(q-(k+i)) * r (k+i) k F * 2^192)
      (u^q * 2^500) (Nat.mul_pos (pow_pos (by omega) _) (by exact Nat.two_pow_pos _))
    refine le_trans ?_ (hbound.trans ?_)
    · split
      · exact Nat.cast_nonneg _
      · exact le_rfl
    rw [choose_eq]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hu.le, Nat.cast_one, Nat.cast_ofNat]
    apply le_of_eq
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring_nf

def exactSample (W : Occupancy) (q a b k i g F G m : ℕ) : ℚ :=
  (Bits.part 1024 (foldAge W q a b large k i g F G) m : ℚ) / ↑(a^(q-(k+i+g)) : ℕ)

theorem sample_upper (W : Occupancy) (q a b k i g F G m : ℕ) (ha : 0 < a) :
    (Flow.sample W q a b k i g F G m : ℚ) ≤ exactSample W q a b k i g F G m + 1 := by
  rw [Flow.sample_eq]
  exact ceil_div_upper _ _ (pow_pos ha _)

theorem sample_zero (W : Occupancy) (q a b k i g F G m : ℕ) (ha : 0 < a)
    (hz : exactSample W q a b k i g F G m = 0) :
    (Flow.sample W q a b k i g F G m : ℚ) = 0 := by
  have hd := pow_pos ha (q-(k+i+g))
  unfold exactSample at hz
  have hm := Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
    (by exact_mod_cast hd.ne'))
  rw [Flow.sample_eq]
  unfold cells
  dsimp only
  rw [hm, zero_add, Nat.div_eq_of_lt (by omega), Nat.cast_zero]

/-- The only packing obligations for a fee digit are the mask and the absence
of a carry into or out of its slot after addition of the rounding constant. -/
structure FeeSlot (l data j raw : ℕ) : Prop where
  mask : Bits.part 1024 ((2^524-1) * Packet.units (l+l+1)) j = 2^(1024-500)-1
  digit : Bits.part 1024 (data + (2^500-1) * Packet.units (l+l+1)) j = raw + (2^500-1)

set_option maxHeartbeats 1000000 in
theorem fee_mask (l j : ℕ) (hl : l ≤ 9) (hj : j ≤ l+l+1) :
    Bits.part 1024 ((2^524-1) * Packet.units (l+l+1)) j = 2^(1024-500)-1 := by
  have all : ((List.range 10).all fun n =>
    (List.range (n+n+2)).all fun t =>
      decide (Bits.part 1024 ((2^524-1) * Packet.units (n+n+1)) t =
        2^(1024-500)-1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp all l (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega)))

theorem fee_upper {l data j raw : ℕ} (h : FeeSlot l data j raw) :
    (Bits.part 1024 (Packet.fee l data) j : ℚ) ≤ (raw : ℚ) / ↑(2^500 : ℕ) + 1 := by
  unfold Packet.fee
  dsimp only
  rw [Bits.fixed _ _ _ _ _ h.mask, h.digit]
  exact ceil_div_upper _ _ (Nat.two_pow_pos _)

theorem trim_price_upper (late : ℕ) (V : Samples) (B : Cube) (k i g c F G C raw : ℕ)
    (h : FeeSlot (k+i) (dot (k+i) (entries V (k+i) g c G C) (B (k+i)))
      (if F = 1 then k+i+1+k else k) raw) :
    (Flow.trim late (Flow.price V B) k i g c F G C : ℚ) ≤
      (raw : ℚ) / ↑(2^500 : ℕ) + 1 := by
  unfold Flow.trim read Flow.price
  rw [Flow.memo_eq]
  dsimp only
  refine le_trans ?_ (fee_upper h)
  apply Nat.cast_le.mpr
  split_ifs <;> omega

#print axioms start_gap
#print axioms trim_gap
#print axioms start_upper
#print axioms sample_upper
#print axioms sample_zero
#print axioms trim_price_upper

end WarmCore.Intake.Shadow
