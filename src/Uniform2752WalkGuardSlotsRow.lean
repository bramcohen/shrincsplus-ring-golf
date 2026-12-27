import Uniform2754ChainWarmProofTraceShadowFee

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.1 of the note Uniform2754WorkerThreeWalkGuard: one output row. When the row passes
the `enough` guard, the fee slots of its packet sum, after scaling by `2^500`, to at most the fee
dot of the row plus `width l · 2^500` (`slots_row`): each slot is `⌈raw_j / 2^500⌉ ≤ raw_j / 2^500 + 1`
(`fee_upper`), and the raw slots add up to the dot (`dot_bound`). -/
namespace WarmCore.Intake.Shadow
open Token Finset

theorem slots_row (V : Samples) (D : Cube) (l i g F G : ℕ) (hl : l ≤ 9)
    (h : Flow.enough V (fun a b c => Packet.bound (D a b c) a) l i g F G = true) :
    (∑ j ∈ range (width l),
        Bits.part 1024 (Packet.fee l (dot l (entries V l i g F G)
          (fun n t => Packet.join (D l n t) l))) j) * 2 ^ 500 ≤
      dot l (entries V l i g F G) (fun n t => Packet.bound (D l n t) l) + width l * 2 ^ 500 := by
  have hp : (0 : ℚ) < ((2 ^ 500 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have per : ∀ j ∈ range (width l),
      Bits.part 1024 (Packet.fee l (dot l (entries V l i g F G)
          (fun n t => Packet.join (D l n t) l))) j * 2 ^ 500 ≤
        rawFee l (entries V l i g F G) (D l) j + 2 ^ 500 := by
    intro j hj
    have hq := fee_upper (fee_slot_of_enough V D l i g F G hl h j (mem_range.mp hj))
    have h2 := mul_le_mul_of_nonneg_right hq hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h2
    exact_mod_cast h2
  rw [Finset.sum_mul]
  refine Nat.le_trans (Finset.sum_le_sum per) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← dot_bound]

#print axioms slots_row
end WarmCore.Intake.Shadow
