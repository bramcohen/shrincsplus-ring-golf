import Alias29TailSize
import Alias29SlotSum
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 70000
theorem roundTail (p d x n : ℕ) (hd : 0<d) (hp : p≤4*d) (hx : x ≤ 2^441) (hn : n≤3) :
    Integer.ceil (p*x) d * 2^n ≤ 2^464 ∧
    ((p:ℚ)/d) * (2^n * dyad x) ≤ dyad (Integer.ceil (p*x) d * 2^n) := by
  have t : Integer.ceil (p*x) d ≤ 4*2^441 := by
    apply Integer.ceilCap _ _ _ hd
    rw [←mul_assoc,mul_comm d]
    exact Nat.mul_le_mul hp hx
  constructor
  · exact (Nat.mul_le_mul t (Nat.pow_le_pow_right (by decide : 0<2) hn)).trans (by decide +kernel)
  rw [mul_comm (Integer.ceil ..),dyadMul,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (dyadCeil (p*x) d hd) (by positivity))
  rw [dyadMul]
  ring
theorem groupBill {u q b s r a c p D : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hj : b<11) (h : soundCount q z) (e : eligible b z)
    (hlaw : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c+z.x ≤ q) (hr : r≤65) (ha : a+c≤6) (hd : 0<D) (hp : p≤4*D^(a+c)) :
    Integer.Tallied (groupAt u q b s a c p D z) (2^464) ∧
    ((p:ℚ)/(D:ℚ)^(a+c)) *
    (blockFee b s q r z.k a c z (action q b z) (price u q (b+1)) / (16*(radix b:ℚ))^(z.k+a+c)) ≤
      Integer.cost (groupAt u q b s a c p D z) r := by
  by_cases hl : z.k+a+c+z.x+min z.y (q-(z.k+a+c)-z.x)<11
  · exact slotSum hs hq hj h e hlaw hb ht hl hr ha hd hp
  have hn (i : ℕ) : action q b z (z.k+a+c) i=false := by
    rw [action,decide_eq_false_iff_not];omega
  have ht' : z.k+a+c≤q := by omega
  have hh := plainPrice u b s q r z.k a c z (action q b z) hlaw hb (ht'.trans hq) ht' hn
  have t := tailSafe hlaw hb ht' hq (nextUniform hs hj)
  have z1 : forwardPower z q (z.k+a+c)≤3 := by unfold forwardPower;unfold soundCount at h;omega
  obtain ⟨sz,val⟩ := roundTail p _ _ _ (pow_pos hd _) hp t z1
  simp only [groupAt,Integer.groupDebt,if_pos (le_of_not_gt hl),Integer.fixedCost]
  rw [Nat.cast_pow] at val
  exact ⟨Integer.fixedTally sz,le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) val⟩
#print axioms groupBill
end
end Short2755.Primary.RootGame.Alias29.Reentry
