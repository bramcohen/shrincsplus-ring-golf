import LateDirectRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset
open Forest.Single.Prefix Mixed.Kernel DirectBand
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

namespace ShortBand
theorem free {u b k e l : ℕ} (h : k+e+l ≤ 10) (m : Masks.Mask) :
    _root_.Alias29.PairLite.freeAt u b k (lanes e l) false 1 m ≤
      2025 * (64^4 * 259200^10) := by
  have r : radix b ≤ 2025 := by unfold radix; split_ifs <;> omega
  let t := cap b + 1
  have a : offer0 b false 1 t t t t ≤ 64*2025 := by simp [t,offer0,rankBase]; omega
  have c : offer1 b false 1 t t t t ≤ 64*2025 := by simp [t,offer1,rankBase]; omega
  have f : offer2 b false 1 t t t t ≤ 64*2025 := by simp [t,offer2,rankBase]; omega
  have g : offer3 b false 1 t t t t ≤ 64*2025 := by simp [t,offer3,rankBase]; omega
  have z : center b 1 t t t t ≤ 259200 := by simp [t,center,rankBase]; omega
  let x (j : ℕ) := decide (j < starts u b)
  have low := DirectBand.band (n:=e) r a c (m 0) (m 1) (x 0) (x 1)
  have high := DirectBand.band (n:=l) r f g (m 2) (m 3) (x 2) (x 3)
  change radix b * _root_.Alias29.PairLite.calcTerm u b k (lanes e l) false 1 m t t t t ≤ _
  rw [termLite]
  apply Nat.mul_le_mul r
  have v := Nat.mul_le_mul (Nat.pow_le_pow_left z k) (Nat.mul_le_mul low high)
  let E := DirectBand.weight e (m 0) * DirectBand.weight e (m 1)
  let L := DirectBand.weight l (m 2) * DirectBand.weight l (m 3)
  have last : 259200^k * (E * 259200^e * (L * 259200^l)) ≤ E * L * 259200^10 := by
    calc
      _ = E * L * 259200^(k+e+l) := by rw [pow_add,pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  have wt (j : ℕ) (hj : j ≤ 10) (p : Bool) : DirectBand.weight j p ≤ 64 := by
    have sq := Nat.pow_le_pow_left hj 2
    cases p <;> simp [DirectBand.weight] <;> omega
  have bound : E * L ≤ 64^4 := by
    rw [show (64:ℕ)^4 = (64*64)*(64*64) by decide]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (wt e (by omega) (m 0)) (wt e (by omega) (m 1)))
      (Nat.mul_le_mul (wt l (by omega) (m 2)) (wt l (by omega) (m 3)))
  apply le_trans _ ((v.trans last).trans (Nat.mul_le_mul_right _ bound))
  simp only [calcTerm,powerEq,lanes,roleCount,Bool.false_eq_true,if_false,if_true,t,x]
  exact le_of_eq (by ac_rfl)

theorem small {u b k e l : ℕ} (h : k+e+l ≤ 10) (i o : Bool) (t : Fin 3) :
    Mixed.Kernel.channelEval u b k (lanes e l) i o t 1 < 2^224 := by
  let F : ℕ := 2025 * (64^4 * 259200^10)
  have one (m d : Mask) :
      Mixed.Kernel.lineItem m (natCode u b k (lanes e l) m false d 1)
        (natCode u b k (lanes e l) m true d 1) t ≤ 4*F := by
    have p := single_le_sum (f:=fun w => natCode u b k (lanes e l) m false w 1)
      (fun _ _ => Nat.zero_le _) (mem_univ d)
    rw [natTotal,← freeAtEq] at p
    have a : natCode u b k (lanes e l) m false d 1 ≤ F :=
      p.trans (free (u:=u) h _)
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

end ShortBand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

namespace Uniform2754.LateProduct.Fast.Direct
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Forest.Single.Prefix Mixed.Kernel
open _root_.Alias29.Radix
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096

def short (u b k e l : ℕ) (i o : Bool) (t s : ℕ) :=
  let z := Raw.matrix u b e l (2^224) (2^2464) (10-(e+l)) i o t
  let a := (z >>> (2464*k)) &&& (2^2464-1)
  (a >>> (224*s)) &&& (2^224-1)

theorem short_eq {u b k e l s : ℕ} {i o : Bool} (t : Fin 3)
    (h : k+e+l ≤ 10) (hs : s ≤ k+e+l) :
    short u b k e l i o t.val s = rate u b k e l i o t.val s := by
  let R := 2^224
  let L := 10-(e+l)
  have len : L+e+l+1 = 11 := by unfold L; omega
  have hk : k ≤ L := by unfold L; omega
  have hr (j : ℕ) (hj : j ≤ L) :
      Mixed.Kernel.channelEval u b j (lanes e l) i o t 1 < R :=
    RapidRank.ShortBand.small (by unfold L at hj; omega) i o t
  have eq := matrixRead u b e l R (R^11) L i o t k hk
    (show 1 ≤ R by unfold R; decide) (by rw [len]) hr
  have z := (congrArg (fun x => unpack R x s) eq).trans
    (readChannel u b k (lanes e l) i o t R s (hr k hk) (Nat.lt_succ_of_le hs))
  have same : Raw.matrix = Mixed.Kernel.matrix := by
    have q : Raw.quoted = Mixed.Kernel.quoted := by rfl
    funext u b e l R T L i o t
    simp only [Raw.matrix,Mixed.Kernel.matrix,q]
  rw [rate_fetch t (by omega) hs, fetchEq _ _ _ _ _ _ _ _ _ _ (by omega) hs]
  refine Eq.trans ?_ z
  simp only [short, same, unpackAt, R, L, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, ← Nat.pow_mul, show 224*11=2464 by decide]

end Uniform2754.LateProduct.Fast.Direct
