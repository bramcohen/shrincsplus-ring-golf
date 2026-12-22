import Alias29ContactsPairBareSlots
import Uniform2754OrderedGapWeightTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
set_option maxRecDepth 12000

private theorem fall_four (n j : ℕ) (hn : n ≤ 24) (hj : j ≤ 4) :
    n.descFactorial j ≤ 24^4 := by
  have e (i : ℕ) : n.descFactorial i ≤ 24^i := by
    induction i with
    | zero => simp
    | succ a ih =>
      rw [Nat.descFactorial_succ,pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  exact (e j).trans (Nat.pow_le_pow_right (by decide) hj)

private theorem fee_four (u b : ℕ) (m : Masks.Mask) :
    let f := Paired.ask u b false (unrestricted b) 1 m
    f 0*(f 1*(f 2*f 3)) ≤ 16 * 262144^(roleCount m true + roleCount m false) := by
  have e (i : Fin 4) :
      Paired.ask u b false (unrestricted b) 1 m i ≤ 2*262144^(if m i then 2 else 0) := by
    have a : vacantSize false 1 i = 64 := by revert i; decide
    rw [Paired.ask,←offAmountEq _ _ _ _ (highQuad b),slotBase,a]
    have r := (limits b).2
    split
    · split
      · exact Nat.zero_le _
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 r)
        (Nat.add_le_add (Nat.mul_le_mul_left 16 r) (Nat.mul_le_mul_right 64 r))) (by decide)
    exact le_rfl
  refine le_trans (Nat.mul_le_mul (e 0) (Nat.mul_le_mul (e 1) (Nat.mul_le_mul (e 2) (e 3)))) ?_
  simp only [roleCount,if_true,Bool.false_eq_true,if_false,pow_add]
  exact le_of_eq (by ring)

private theorem free_bound (u b k x y : ℕ) (m : Mask) (h : k+x+y ≤ 24) :
    freeCode u b k (counts x y) m false 1 ≤ 2048 * (24^4 * 24^4 * 262144^24 * 16) := by
  rw [freeCode,show (fun _ : Fin 4 => cap b + 1) = unrestricted b by rfl,manualEq _ _ _ _ _ _ _ _ (highQuad b)]
  refine Nat.mul_le_mul (limits b).2 ?_
  let d := masksEquiv m
  have z (i : Fin 4) : slotRate u b false (unrestricted b) 1 i ≤ 131072 := by
    have a : vacantSize false 1 i = 64 := by revert i; decide
    rw [slotRate,←offAmountEq _ _ _ _ (highQuad b),slotBase,a]
    split
    · exact Nat.zero_le _
    exact Nat.mul_le_mul_right 64 (limits b).2
  have w (i : Bool) : bandRateAt u b false (unrestricted b) 1 i ≤ 262144 := by
    cases i
    · exact Nat.add_le_add (z 0) (z 1)
    exact Nat.add_le_add (z 2) (z 3)
  have c : centerDigits b (unrestricted b) 1 ≤ 262144 := by
    rw [centerEq]
    simp only [RapidRank.center,unrestricted,le_refl,if_true,rankBase]
    have r := (limits b).2
    omega
  have roles (i : Bool) : roleCount d i ≤ 4 := by
    unfold roleCount
    split <;> split <;> split <;> decide
  unfold manualTerm
  change y.descFactorial (roleCount d true) * x.descFactorial (roleCount d false) * _ * _ ≤ _
  by_cases hy : y < roleCount d true
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hy,zero_mul,zero_mul,zero_mul];exact Nat.zero_le _
  by_cases hx : x < roleCount d false
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hx,mul_zero,zero_mul,zero_mul];exact Nat.zero_le _
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (fall_four y _ (by omega) (roles true)) (fall_four x _ (by omega) (roles false)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left c k) (Nat.mul_le_mul
      (Nat.pow_le_pow_left (w true) (y-roleCount d true))
      (Nat.pow_le_pow_left (w false) (x-roleCount d false))))) (fee_four u b d)) ?_
  have p : k+((y-roleCount d true)+(x-roleCount d false))+
      (roleCount d true+roleCount d false) ≤ 24 := by omega
  rw [←pow_add 262144 (y-roleCount d true),←pow_add 262144 k,
    mul_comm 16,←mul_assoc _ _ 16,mul_assoc (24^4 * 24^4),←pow_add 262144]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) p))

open _root_.Alias29.Radix Batch Prefix.Mixed
theorem port_small (u b k : ℕ) (i : Bool) (z : Port) (x y : ℕ) (h : k+x+y ≤ 24) :
    portCode u b k i z x y 1 < 2^496 := by
  let B : ℕ := 2048 * (24^4 * 24^4 * 262144^24 * 16)
  have each (d : Mask) :
      natCode u b k (counts x y) (needMask i d) false d 1 ≤ B := by
    have t := single_le_sum (f:=fun a => natCode u b k (counts x y) (needMask i d) false a 1)
      (fun _ _ => Nat.zero_le _) (mem_univ d)
    rw [natTotal] at t
    exact t.trans (free_bound _ _ _ _ _ _ h)
  have card : Fintype.card Mask = 16 := by
    rw [Fintype.card_congr masksEquiv]
    simp [Masks.Mask]
  unfold portCode
  apply lt_of_le_of_lt (b:=∑ _d : Mask, 4*B)
  · refine sum_le_sum fun d _ => ?_
    split
    · exact Nat.mul_le_mul (by split <;> decide) (each d)
    exact Nat.zero_le _
  rw [sum_const,card_univ,card,smul_eq_mul]
  unfold B
  decide

theorem single_read (u b n k : ℕ) (i : Bool) (z : Port) (s x y : ℕ)
    (l : k+x+y ≤ n) (hs : s ≤ k+x+y) (h : k+x+y ≤ 24) :
    flow u b n k i z s x y =
      (unpack (2^496) (signedPort u b k i z x y (2^496)).toNat s:ℚ) /
        denominator b (k+x+y) := by
  apply flow_digit _ _ _ _ _ _ _ _ _ _ l hs
  rw [signed_port]
  exact_mod_cast port_small u b k i z x y h

#print axioms port_small
#print axioms single_read
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
