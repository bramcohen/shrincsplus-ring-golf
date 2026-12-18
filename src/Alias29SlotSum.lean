import Alias29SlotPrice
import Alias29BlockMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 70000
theorem slotNonneg (u q b s r a c : ℕ) (z : Count) (i : ℕ) : 0 ≤ slotPrice u q b s r a c z i := by
  unfold slotPrice
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (posPrice ..)
  simp only [piece]
  refine add_nonneg (sum_nonneg fun j _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (posPrice ..))
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (posPrice ..)) ?_))
    (mul_nonneg (Nat.cast_nonneg _) (posPrice ..))
  split <;> norm_num
theorem slotsExact {u q b s r a c : ℕ} {z : Count}
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c≤28) :
    blockFee b s q r z.k a c z (action q b z) (price u q (b+1)) / (16*(radix b:ℚ))^(z.k+a+c) =
      (∑ i ∈ range (z.k+a+c+1), slotPrice u q b s r a c z i) / divCost b z.k a c := by
  by_cases h : z.k+a+c≥7 ∨ z.k=0
  · simp only [slotPrice,if_pos h]
    exact flatBill _ _ _ _ _ _ _ _ _ _ (by unfold Integer.legalSlot at hs;omega) ht h
  simp only [slotPrice,if_neg h]
  exact mixBill _ _ _ _ _ _ _ _ _ _ hs hb (by omega) (by omega)
def groupAt (u q b s a c p D : ℕ) (z : Count) :=
  Integer.groupDebt b (Integer.shape b) s z.k a c z.x z.y z.tx z.ty q p D
    (Integer.memo (Integer.uniform u q (10-b))) (Integer.memo (Integer.phase u q (10-b)))
theorem slotSum {u q b s r a c p D : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hj : b<11) (h : soundCount q z) (e : eligible b z)
    (hlaw : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c+z.x ≤ q) (hl : z.k+a+c+z.x+min z.y (q-(z.k+a+c)-z.x)<11)
    (hr : r≤65) (ha : a+c≤6) (hd : 0<D) (hp : p≤4*D^(a+c)) :
    Integer.Tallied (groupAt u q b s a c p D z) (2^464) ∧
    ((p:ℚ)/(D:ℚ)^(a+c)) *
    (blockFee b s q r z.k a c z (action q b z) (price u q (b+1)) / (16*(radix b:ℚ))^(z.k+a+c)) ≤
      Integer.cost (groupAt u q b s a c p D z) r := by
  let t := z.k+a+c
  let den := Integer.divisor (Integer.shape b) z.k a c
  let m := Integer.ceil (p*Integer.S) (D^(a+c)*den)
  let f := fun i => Integer.edge b (Integer.shape b) s z.k a c i m (slotWord u q b z t i)
  have he : groupAt u q b s a c p D z = Integer.total3 f (t+1) := by
    simp only [groupAt,Integer.groupDebt,if_neg (not_le.mpr hl),Integer.memoEq]
    rfl
  have each (i : ℕ) (hi : i<t+1) : Integer.Tallied (f i) (2^460) ∧
      dyad m * slotPrice u q b s r a c z i ≤ Integer.cost (f i) r := by
    apply slotBill hs hq hj h e hlaw hb ht hl (Nat.le_of_lt_succ hi) hr
    exact Integer.weightedLimit _ _ _ _ _ _ _ _ (by omega) (Nat.le_of_lt_succ hi)
      hlaw hb ha (pow_pos hd _) hp
  have hsize : (t+1)*2^460 ≤ 2^464 :=
    (Nat.mul_le_mul_right _ (show t+1≤11 by unfold t;omega)).trans (by decide +kernel)
  obtain ⟨htal,hcost⟩ := Integer.tallySum f _ _ (hsize.trans_lt (by decide +kernel)) (fun i hi => (each i hi).1)
  rw [he,hcost r hr,slotsExact hlaw hb (by omega)]
  refine ⟨htal.weaken hsize,?_⟩
  have hd' : 0<den := divisorPos .. 
  have hround : (p:ℚ)/↑(D^(a+c)*den) ≤ dyad m := dyadUp _ _ (by positivity)
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hround
    (sum_nonneg fun i (_ : i ∈ range (t+1)) => slotNonneg u q b s r a c z i)) ?_)
  · unfold divCost den t
    rw [Nat.cast_mul,Nat.cast_pow]
    ring
  rw [mul_sum]
  exact sum_le_sum fun i hi => (each i (mem_range.mp hi)).2
#print axioms slotSum
end
end Short2755.Primary.RootGame.Alias29.Reentry
