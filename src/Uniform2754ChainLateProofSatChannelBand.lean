import Alias29ContactsPairBareSlots
import Uniform2754ChainPrefixProofKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset
open Forest.Single.Prefix Mixed.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private theorem slot_bound {b p : ℕ} (r : radix b ≤ 2025) (hp : p ≤ 64*2025)
    (m x : Bool) :
    10^(if m then 2 else 0) * reserve m x b p ≤
      512 * 259200^(if m then 2 else 0) := by
  cases m
  · simp [reserve]
  cases x
  · change 10^2 * (128*radix b*(16*radix b+p)) ≤ 512 * 259200^2
    exact (Nat.mul_le_mul_left (10^2) (Nat.mul_le_mul (Nat.mul_le_mul_left 128 r)
      (Nat.add_le_add (Nat.mul_le_mul_left 16 r) hp))).trans (by decide)
  · simp [reserve]

private theorem band_bound {b n a c : ℕ} (r : radix b ≤ 2025)
    (hn : n ≤ 10) (ha : a ≤ 64*2025) (hc : c ≤ 64*2025) (p q x y : Bool) :
    let h := (if p then 2 else 0) + (if q then 2 else 0)
    n.descFactorial h * (factorAt x a + factorAt y c)^(n-h) *
      (reserve p x b a * reserve q y b c) ≤ 512^2 * 259200^n := by
  intro h
  by_cases le : h ≤ n
  · have slots : 10^h * (reserve p x b a * reserve q y b c) ≤ 512^2 * 259200^h := by
      unfold h
      rw [pow_add,pow_add,pow_two]
      exact (by
        convert Nat.mul_le_mul (slot_bound r ha p x) (slot_bound r hc q y) using 1 <;> ac_rfl)
    have f : factorAt x a + factorAt y c ≤ 259200 := by
      unfold factorAt
      split_ifs <;> omega
    calc
      _ = (n.descFactorial h * (reserve p x b a * reserve q y b c)) *
          (factorAt x a + factorAt y c)^(n-h) := by ac_rfl
      _ ≤ 512^2 * 259200^h * 259200^(n-h) := Nat.mul_le_mul
        ((Nat.mul_le_mul_right _ ((Nat.descFactorial_le_pow n h).trans
          (Nat.pow_le_pow_left hn h))).trans slots) (Nat.pow_le_pow_left f _)
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le le]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp le),zero_mul,zero_mul]
    exact Nat.zero_le _

private theorem unrestricted_bound {u b k e l : ℕ} (h : k+e+l ≤ 10)
    (m : Masks.Mask) :
    _root_.Alias29.PairLite.freeAt u b k (lanes e l) false 1 m ≤
      2025 * (512^4 * 259200^10) := by
  have r : radix b ≤ 2025 := by unfold radix; split_ifs <;> omega
  let t := cap b + 1
  have a : offer0 b false 1 t t t t ≤ 64*2025 := by
    simp [t,offer0,rankBase]; omega
  have c : offer1 b false 1 t t t t ≤ 64*2025 := by
    simp [t,offer1,rankBase]; omega
  have f : offer2 b false 1 t t t t ≤ 64*2025 := by
    simp [t,offer2,rankBase]; omega
  have g : offer3 b false 1 t t t t ≤ 64*2025 := by
    simp [t,offer3,rankBase]; omega
  have z : center b 1 t t t t ≤ 259200 := by
    simp [t,center,rankBase]; omega
  let x (j : ℕ) := decide (j < starts u b)
  have low := band_bound r (show e ≤ 10 by omega) a c (m 0) (m 1) (x 0) (x 1)
  have high := band_bound r (show l ≤ 10 by omega) f g (m 2) (m 3) (x 2) (x 3)
  change radix b * _root_.Alias29.PairLite.calcTerm u b k (lanes e l) false 1 m t t t t ≤ _
  rw [termLite]
  apply Nat.mul_le_mul r
  have v := Nat.mul_le_mul (Nat.pow_le_pow_left z k) (Nat.mul_le_mul low high)
  have endBound : 259200^k * (512^2 * 259200^e * (512^2 * 259200^l)) ≤
      512^4 * 259200^10 := by
    calc
      _ = 512^4 * 259200^(k+e+l) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  apply le_trans _ (v.trans endBound)
  simp only [calcTerm,powerEq,lanes,roleCount,Bool.false_eq_true,if_false,if_true,t,x]
  exact le_of_eq (by ac_rfl)

/-- At evaluation point one every channel fits in 544 bits for all blocks through total degree ten. -/
theorem channel_bound10 {u b k e l : ℕ} (h : k+e+l ≤ 10)
    (i o : Bool) (t : Fin 3) :
    Mixed.Kernel.channelEval u b k (lanes e l) i o t 1 < 2^544 := by
  let F : ℕ := 2025 * (512^4 * 259200^10)
  have one (m d : Mask) :
      Mixed.Kernel.lineItem m (natCode u b k (lanes e l) m false d 1)
        (natCode u b k (lanes e l) m true d 1) t ≤ 4*F := by
    have p := single_le_sum (f:=fun w => natCode u b k (lanes e l) m false w 1)
      (fun _ _ => Nat.zero_le _) (mem_univ d)
    rw [natTotal,← freeAtEq] at p
    have a : natCode u b k (lanes e l) m false d 1 ≤ F :=
      p.trans (unrestricted_bound (u:=u) h _)
    have y := thinCode u b k (lanes e l) 1 m d
    unfold Mixed.Kernel.lineItem
    split_ifs <;> omega
  unfold Mixed.Kernel.channelEval
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 4*F) ?_) ?_
  · intro d _
    split
    · exact one _ _
    exact Nat.zero_le _
  · rw [sum_const,card_univ,smul_eq_mul,show Fintype.card Mask = 16 by
        simp [Mask,Fintype.card_finset]]
    unfold F
    decide +kernel

#print axioms channel_bound10
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
