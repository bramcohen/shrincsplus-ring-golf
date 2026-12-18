import Uniform2754ChainDetailedDiscount
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]


theorem liftOrd (l : ℕ) (z : ℚ) :
    4^l*z / (Group.hFee (Group.spikeH l)^l) = (if l=1 then 4 else 1)*z := by
  by_cases h : l=1
  · simp [h,Group.hFee,Group.spikeH]
  simp [h,Group.hFee,Group.spikeH]

theorem waivedPrice (blob : Full.Blob) (p : S) {q u b : ℕ} (s : Mix.State) (i a w l : ℕ)
    (hu : Width u) (hb : b < 11) (hq : 1 ≤ q) (cap : q ≤ 28)
    (hc : Mix.count s ≤ ChainCompact.Page.cap q)
    (hk : s.k+(a+w+l) ≤ q) (ne : ¬Full.detailed q b s (a+w) l) :
    Spill.uplift a w l * radiusAt q u b s.k (a+w+l) * (111/100)^spent s l ≤
      route blob p q u b s i (a+w) l (Group.spikeW a w l) := by
  have hh : 2*(s.x+s.y)+s.h ≤ 27 := by
    unfold Mix.count ChainCompact.Page.cap at hc
    omega
  have hupl : 0 ≤ Spill.uplift a w l := by unfold Spill.uplift;split_ifs <;> norm_num
  have hr : 0 ≤ radiusAt q u b s.k (a+w+l) := by rw [radiusRead hu hb hq cap _ _ hk];positivity
  have zero : Full.W blob p q u b s i =
      2 * Full.P blob p q u b s i 0 1 ∨ Group.spikeW a w l = false := by
    by_cases h : Group.spikeW a w l = true
    · simp [Group.spikeW] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      left
      exact if_neg ne
    exact Or.inr (Bool.eq_false_iff.mpr h)
  let D := Selection.volume (config q u b s)
  have localEq : route blob p q u b s i (a+w) l (Group.spikeW a w l) =
      (if Group.spikeW a w l then (2:ℚ) else 1) *
        (((Full.P blob p q u b s i l (a+w):ℚ)/D) / Group.hFee (Group.spikeH l)^l) +
      Spill.uplift a w l * ((Full.Z q u b s (a+w+l):ℚ)/D) := by
    unfold route offers Small.waived ordinary spike pad Mix.unitPrice Spill.uplift
    dsimp only [Full.prices]
    split
    · rename_i h
      rw [zero.resolve_right (by simp [h])]
      simp [Group.spikeW] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simp [D,mul_div_assoc]
    simp [D]
  rw [localEq,Full.P,Full.Z]
  dsimp only [D]
  by_cases h : s.k + (a+w+l) > 8
  · rw [if_pos h,if_pos h,Nat.cast_zero,zero_div,zero_div,mul_zero,zero_add,
      feeCost hu hb hq cap s _ _ hk hh]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hupl hr)
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  rw [if_neg h,if_neg ne,if_neg h,Nat.cast_zero,zero_div,mul_zero,add_zero,
    Nat.cast_mul,mul_div_assoc,feeCost hu hb hq cap s _ _ hk (by omega)]
  push_cast
  rw [liftOrd,Spill.uplift,spent]
  exact le_of_eq (by ring)
#print axioms waivedPrice
end
end Uniform2754.ChainDetailed
