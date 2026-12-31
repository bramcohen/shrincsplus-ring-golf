import Alias29ContactsPairBareSlots
import Uniform2754ChainPrefixProofKernel

import Uniform2754LateProductRateSpec
import Uniform2754ChainPrefixProofMatRow

/-! LateFormula2752. Normalize before bounding the degree. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset
open Forest.Single.Prefix Mixed.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private theorem slotNormalized {b p : ℕ} (hp : p ≤ 64*radix b)
    (m x : Bool) :
    28^(if m then 2 else 0) * reserve m x b p ≤
      512 * (128*radix b)^(if m then 2 else 0) := by
  cases m
  · simp [reserve]
  cases x
  · change 28^2 * (128*radix b*(16*radix b+p)) ≤ 512 * (128*radix b)^2
    calc
      _ ≤ 28^2 * (128*radix b*(16*radix b+64*radix b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hp))
      _ ≤ _ := by unfold radix; split_ifs <;> decide +kernel
  · simp [reserve]

private theorem bandNormalized {b n a c : ℕ}
    (hn : n ≤ 28) (ha : a ≤ 64*radix b) (hc : c ≤ 64*radix b) (p q x y : Bool) :
    let h := (if p then 2 else 0) + (if q then 2 else 0)
    n.descFactorial h * (factorAt x a + factorAt y c)^(n-h) *
      (reserve p x b a * reserve q y b c) ≤ 512^2 * (128*radix b)^n := by
  intro h
  by_cases le : h ≤ n
  · have slots : 28^h * (reserve p x b a * reserve q y b c) ≤ 512^2 * (128*radix b)^h := by
      unfold h
      rw [pow_add,pow_add,pow_two]
      exact (by
        convert Nat.mul_le_mul (slotNormalized (b := b) ha p x) (slotNormalized (b := b) hc q y) using 1 <;> ac_rfl)
    have f : factorAt x a + factorAt y c ≤ (128*radix b) := by
      unfold factorAt
      split_ifs <;> omega
    calc
      _ = (n.descFactorial h * (reserve p x b a * reserve q y b c)) *
          (factorAt x a + factorAt y c)^(n-h) := by ac_rfl
      _ ≤ 512^2 * (128*radix b)^h * (128*radix b)^(n-h) := Nat.mul_le_mul
        ((Nat.mul_le_mul_right _ ((Nat.descFactorial_le_pow n h).trans
          (Nat.pow_le_pow_left hn h))).trans slots) (Nat.pow_le_pow_left f _)
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le le]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp le),zero_mul,zero_mul]
    exact Nat.zero_le _

private theorem allNormalized {u b k e l : ℕ} (hb : b < 8) (h : k+e+l ≤ 28)
    (m : Masks.Mask) :
    _root_.Alias29.PairLite.freeAt u b k (lanes e l) false 1 m ≤
      radix b * (512^4 * (128*radix b)^(k+e+l)) := by
  let t := cap b + 1
  have a : offer0 b false 1 t t t t ≤ 64*radix b := by
    simp [t,offer0,rankBase] <;> omega
  have c : offer1 b false 1 t t t t ≤ 64*radix b := by
    simp [t,offer1,rankBase] <;> omega
  have f : offer2 b false 1 t t t t ≤ 64*radix b := by
    simp [t,offer2,rankBase] <;> omega
  have g : offer3 b false 1 t t t t ≤ 64*radix b := by
    simp [t,offer3,rankBase] <;> omega
  have z : center b 1 t t t t ≤ (128*radix b) := by
    simp [t,center,rankBase] <;> omega
  let x (j : ℕ) := decide (j < starts u b)
  have low := bandNormalized (b := b) (show e ≤ 28 by omega) a c (m 0) (m 1) (x 0) (x 1)
  have high := bandNormalized (b := b) (show l ≤ 28 by omega) f g (m 2) (m 3) (x 2) (x 3)
  change radix b * _root_.Alias29.PairLite.calcTerm u b k (lanes e l) false 1 m t t t t ≤ _
  rw [termLite]
  apply Nat.mul_le_mul_left
  have v := Nat.mul_le_mul (Nat.pow_le_pow_left z k) (Nat.mul_le_mul low high)
  have endBound : (128*radix b)^k * (512^2 * (128*radix b)^e * (512^2 * (128*radix b)^l)) ≤
      512^4 * (128*radix b)^(k+e+l) := by
    apply le_of_eq
    rw [pow_add,pow_add]
    ring
  apply le_trans _ (v.trans endBound)
  simp only [calcTerm,powerEq,lanes,roleCount,Bool.false_eq_true,if_false,if_true,t,x]
  exact le_of_eq (by ac_rfl)

theorem channelNormalized {u b k e l : ℕ} (hb : b < 8) (h : k+e+l ≤ 28)
    (i o : Bool) (t : Fin 3) :
    Mixed.Kernel.channelEval u b k (lanes e l) i o t 1 ≤
      64 * (radix b * (512^4 * (128*radix b)^(k+e+l))) := by
  let F : ℕ := radix b * (512^4 * (128*radix b)^(k+e+l))
  have one (m d : Mask) :
      Mixed.Kernel.lineItem m (natCode u b k (lanes e l) m false d 1)
        (natCode u b k (lanes e l) m true d 1) t ≤ 4*F := by
    have p := single_le_sum (f:=fun w => natCode u b k (lanes e l) m false w 1)
      (fun _ _ => Nat.zero_le _) (mem_univ d)
    rw [natTotal,← freeAtEq] at p
    have a : natCode u b k (lanes e l) m false d 1 ≤ F :=
      p.trans (allNormalized (u:=u) hb h _)
    have y := thinCode u b k (lanes e l) 1 m d
    unfold Mixed.Kernel.lineItem
    split_ifs <;> omega
  unfold Mixed.Kernel.channelEval
  refine le_trans (sum_le_sum (g:=fun _ => 4*F) ?_) ?_
  · intro d _
    split
    · exact one _ _
    exact Nat.zero_le _
  · rw [sum_const,card_univ,smul_eq_mul,show Fintype.card Mask = 16 by
        simp [Mask,Fintype.card_finset]]
    unfold F
    exact le_of_eq (by ring)

#print axioms slotNormalized
#print axioms bandNormalized
#print axioms allNormalized
#print axioms channelNormalized

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank


namespace Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Forest.Single.Prefix Mixed.Kernel Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

private theorem fetchFormula (u b k e l : ℕ) (i o : Bool) (t : Fin 3) (s : ℕ)
    (h : k+e+l ≤ 28) :
    K u b k e l i o t.val s = fetch u b e l (28-(e+l)) i o t k s := by
  simp only [K, Raw.readRate, rates, fetch, slab, radixFor, unpackAt,
    show 28-(e+l)+e+l+1 = 28+1 by omega]
  rfl

theorem coeffCap {u b k e l t s : ℕ} {i o : Bool}
    (hb : b < 8) (h : k+e+l ≤ 28) (ht : t < 3) (hs : s ≤ k+e+l) :
    K u b k e l i o t s ≤ 2^120 * Dot.unit b (k+e+l) := by
  rw [fetchFormula u b k e l i o ⟨t,ht⟩ s h, fetchEq _ _ _ _ _ _ _ _ _ _ (by omega) hs]
  have z := RapidRank.channelNormalized (u := u) hb h i o ⟨t,ht⟩
  rw [← channelPoly] at z
  simp only [poly, one_pow, mul_one] at z
  refine (single_le_sum (f := fun x => channel u b k (lanes e l) i o x ⟨t,ht⟩)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hs))).trans ?_
  refine z.trans ?_
  let r := Alias29.FastRows.radix b
  let j := k+e+l
  change 64 * (r * (512^4 * (128*r)^j)) ≤ 2^120 * (4*(16*r)^(j+1))
  calc
    _ = (2^36 * 8^j) * (4*(16*r)^(j+1)) := by
      rw [show 128*r = 8*(16*r) by ring, mul_pow, pow_succ (16*r) j]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (2^36)
      (Nat.pow_le_pow_right (by decide : 0 < (8:ℕ)) h)).trans (by decide +kernel))

theorem laneCap {u b k d e r : ℕ} {i : Bool} (hb : b < 8) (hk : k+d ≤ 28)
    (he : e ≤ d) (hr : r < 4*(k+d+1)) :
    count u b k d e i r * 2^304 ≤ 2^425 * Dot.unit b (k+d) := by
  have bound (t : ℕ) (ht : t < 3) :
      K u b k e (d-e) i (decide (r%4 ≥ 2)) t (r/4) ≤ 2^120 * Dot.unit b (k+d) := by
    have z := coeffCap (u := u) (i := i) (o := decide (r%4 ≥ 2)) (k := k)
      (e := e) (l := d-e) (s := r/4) hb (by omega) ht (by omega)
    rwa [show k+e+(d-e) = k+d by omega] at z
  have cap : count u b k d e i r ≤ 2 * (2^120 * Dot.unit b (k+d)) := by
    unfold count
    have h0 := bound 0 (by decide)
    have h1 := bound 1 (by decide)
    have h2 := bound 2 (by decide)
    try dsimp only
    split <;> omega
  exact (Nat.mul_le_mul_right _ cap).trans (le_of_eq (by ring))

#print axioms fetchFormula
#print axioms coeffCap
#print axioms laneCap
end
end Uniform2754.LateProduct.Fast
