import LateDirectSpans
import LateDirectMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Mass
open Contacts Paths Finset _root_.Alias29.CDF
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

def occupied (m : Masks.Mask) :=
  (m 0).toNat + ((m 1).toNat + ((m 2).toNat + (m 3).toNat))

def fee (k d h : ℕ) :=
  if 2*h ≤ d then 32400^k * (20*32400*32400)^h *
    (d^(2*h) * (16*32400)^(d-2*h)) else 0

def subtotal (k d : ℕ) := ∑ h ∈ range 5, fee k d h

def ceiling (k d : ℕ) := 16 * (2025 * (16 * (4 * (16 * subtotal k d))))

variable {t : Quad} {c : ℕ}

theorem band_le (ht : ∀ i, t i ≤ cap 8+1) (hc : c < 4) (a : Bool) :
    perBand 8 c t 1 a ≤ 8*32400 := by
  change _ ≤ 129600 + 129600
  cases a
  · exact Nat.add_le_add (offer_le ht hc 0) (offer_le ht hc 1)
  exact Nat.add_le_add (offer_le ht hc 2) (offer_le ht hc 3)

theorem slot_le (ht : ∀ i, t i ≤ cap 8+1) (hc : c < 4) (m : Masks.Mask) (i : Fin 4) :
    asked 8 c t 1 m i ≤ 2 * (20*32400*32400)^(m i).toNat := by
  have h := offer_le ht hc i
  rw [asked]
  have r : radix (8 : Fin 11).val = 2025 := by decide
  rw [r]
  cases hq : m i <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.toNat_false,
    Bool.toNat_true,pow_zero,pow_one] <;> omega

theorem slots_le (ht : ∀ i, t i ≤ cap 8+1) (hc : c < 4) (m : Masks.Mask) :
    asked 8 c t 1 m 0 * (asked 8 c t 1 m 1 * (asked 8 c t 1 m 2 * asked 8 c t 1 m 3)) ≤
      16 * (20*32400*32400)^occupied m := by
  have h := slot_le ht hc m
  refine (Nat.mul_le_mul (h 0) (Nat.mul_le_mul (h 1) (Nat.mul_le_mul (h 2) (h 3)))).trans ?_
  rw [occupied,pow_add,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem term_le (ht : ∀ i, t i ≤ cap 8+1) (hc : c < 4) (k d : ℕ) (m : Masks.Mask) :
    (∑ e ∈ range (d+1), d.choose e *
      manual 8 c k (fun j => if j then d-e else e) t 1 m) ≤ 16 * subtotal k d := by
  let h := occupied m
  let a := roleCount m false
  let b := roleCount m true
  let x := perBand 8 c t 1 false
  let y := perBand 8 c t 1 true
  let p := asked 8 c t 1 m 0 * (asked 8 c t 1 m 1 * (asked 8 c t 1 m 2 * asked 8 c t 1 m 3))
  have roles : a+b = 2*h ∧ h < 5 := by
    unfold a b h roleCount occupied
    cases m 0 <;> cases m 1 <;> cases m 2 <;> cases m 3 <;> decide
  have hx : x+y ≤ 16*32400 := by
    change _ ≤ 8*32400 + 8*32400
    exact Nat.add_le_add (band_le ht hc false) (band_le ht hc true)
  calc
    _ = cutCenter 8 c t 1 ^ k * p * (∑ e ∈ range (d+1), d.choose e *
        (e.descFactorial a * (d-e).descFactorial b) * x^(e-a) * y^(d-e-b)) := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp only [manual, a,b,x,y,p,Bool.false_eq_true,if_true,if_false]
      ac_rfl
    _ ≤ 16 * fee k d h := by
      rw [mergePowers,roles.1,fee]
      split
      · refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_left (center_le ht hc) k) (slots_le ht hc m))
          (Nat.mul_le_mul (Nat.descFactorial_le_pow d (2*h)) (Nat.pow_le_pow_left hx _))) ?_
        unfold h
        exact le_of_eq (by ring)
      · next bad =>
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : d < 2*h), zero_mul,mul_zero,mul_zero]
    _ ≤ _ := Nat.mul_le_mul_left _ (single_le_sum (f:=fee k d)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr roles.2))

theorem side_le (m : Mask) (x : Masks.Mask) : sideWeight false (orientInt m x) ≤ 1 := by
  have v : ∀ a b c d e f g h : Bool, sideWeight false (signAxis a b *
      (signAxis c d * (signAxis e f * signAxis g h))) ≤ 1 := by decide +kernel
  rw [signProductEq,signProduct]
  exact v ..

theorem bounded_sum {α : Type} [Fintype α] {f : α → ℕ} {x q : ℕ}
    (card : Fintype.card α = q) (h : ∀ a, f a ≤ x) : ∑ a, f a ≤ q*x := by
  refine (sum_le_sum (s:=univ) (g:=fun _ => x) (fun a _ => h a)).trans ?_
  simp [card]

theorem signed_le (hc : c < 4) (k d : ℕ) (i : Bool) (m : Mask) (fit : fits c m) :
    (∑ e ∈ range (d+1), d.choose e *
      signedTerm 8 c 16 k (fun j => if j then d-e else e) (needMask i m) 1 m false) ≤
      2025 * (16 * (4 * (16 * subtotal k d))) := by
  simp only [signedTerm,mul_sum]
  rw [sum_comm]
  refine bounded_sum (by rw [Fintype.card_fin]; decide) fun a => ?_
  rw [sum_comm]
  refine bounded_sum (by simp [Masks.Mask]) fun x => ?_
  have ht : ∀ j, testShort 8 c a x j ≤ cap 8 + 1 :=
    testBound 8 a (fun j => decide (j.val ≤ c) && x j)
  refine le_trans ?_ (Nat.mul_le_mul_left 4
    (term_le ht hc k d (masksEquiv (needMask i m))))
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [manualShort 8 c 16 k _ _ _ 1 (by decide) ht (scope c m i fit), mul_left_comm 4]
  refine Nat.mul_le_mul_left _ ?_
  refine le_trans (Nat.mul_le_mul_right _ (side_le (fixedMask c m) x)) ?_
  rw [one_mul]
  exact Nat.mul_le_mul_right _ (by split <;> decide)

theorem flag_eq (hc : c < 4) (k e l : ℕ) (i : Bool) :
    (∑ o : Bool, Ending.pair 8 c k e l i o false 1) =
      ∑ m : Mask, if fits c m then
        signedTerm 8 c 16 k (fun j => if j then l else e) (needMask i m) 1 m false else 0 := by
  unfold Ending.pair
  simp only [← sumBits 8 c 16 k _ 1 i _ false (by decide) hc, unfoldSide]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool]
  cases byFlag i m <;> simp

theorem upper (hc : c < 4) (k d : ℕ) (i : Bool) (h : k+d ≤ 28) :
    (∑ s : Fin 29, Kernel.Sat.Numeric.Diagonal.column (sliced c k i) d s) ≤
      ceiling k d := by
  refine (Kernel.Sat.Numeric.Diagonal.column_sum hc i h).trans ?_
  simp only [flag_eq hc,mul_sum]
  rw [sum_comm]
  unfold ceiling
  refine bounded_sum (by simp [Mask]) fun m => ?_
  by_cases fit : fits c m
  · simp only [if_pos fit]
    exact signed_le hc k d i m fit
  simp [fit]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Mass
