import Uniform2754LateProductQuote
import Uniform2754LateProductRates
import Uniform2754LateProductRoot
import Uniform2754ChainPrefixProofShortBook

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open _root_.Alias29.Radix

open Paired.Forest.Single.Prefix.Mixed.Ending
open Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

def WithinTariff (n u c : ℕ) (T : Prices) := ∀ h m a, h ≤ m → m ≤ a → a ≤ n →
  h ≤ 3 → m ≤ h+1 → T h m a ≤ tariff n u c h m a

theorem fine_upper_price {n u c j s : ℕ} {T : Prices} (ht : WithinTariff n u c T)
    (hn : n ≤ 28) (hs : s ≤ j) (w : Window) (o : Bool) :
    finePage n (32+c) T w o j s ≤
    atProfile n u c j o (w.x+w.y+w.z) (flag w.tx) (flag w.ty) (flag w.tz) := by
  let r := min n (s+(j-s)+w.x+min w.y (n-w.x-j)+w.z)
  let a := min n (j+(w.x+w.y+w.z))
  let h := (if o then 1 else 0) + flag w.tx + flag w.ty
  let t := if c=0 then flag w.tz else 0
  have hr : r ≤ a := by unfold r a; omega
  have ha : a ≤ n := Nat.min_le_left _ _
  have hh : h ≤ 3 := by
    have := flag_le w.tx
    have := flag_le w.ty
    unfold h
    split <;> omega
  have hz : t ≤ 1 := by unfold t; split; exact flag_le _; decide
  unfold finePage
  simp only [show (32+c=32) ↔ c=0 by omega]
  change T (min r h) (min r (h+t)) r ≤ rawPrice n u c (min a h) (min a (h+t)) a
  rw [← rawPrice_eq _ _ _ _ _ _ hn]
  refine (ht _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  exact intMono n (2^176) (V n u c) (min r h) (min r (h+t)) r (min a h)
    (min a (h+t)) a (by omega) (by omega) hr (by omega) (by omega) ha

abbrev EndRate := ℕ → ℕ → ℕ → ℕ → Bool → Bool → ℕ

structure EndSpec (H : EndRate) : Prop where
  total : ∀ {c k e l : ℕ} (i o : Bool), c < 2 → k+e+l ≤ 28 →
    H c k e l i o = ∑ s : Fin 29, library 28 8 c k i e l o s
  support : ∀ {c k e l : ℕ} (i o : Bool) (s : Fin 29), c < 2 → k+e+l ≤ 28 →
    k+e+l < s.val → library 28 8 c k i e l o s = 0
  zero : ∀ {c k e l : ℕ} {i o : Bool}, 0 < l → H c k e l i o = 0

def finalTable (H : EndRate) (n u c k : ℕ) (a : Params) (i : Bool) : Table :=
  fun e l => (∑ o : Bool, (H c k e l i o : ℚ) *
    ((fastPeak n u c a (k+e+l) o : ℚ)/2^212)) / denominator 8 (k+e+l)

def billTable (n c : ℕ) (T : Prices) (w : Window) (i : Bool) : Table :=
  fun e l => (contracted (finePage n (32+c) T w) (library 28 8 c w.k i) w.k e l : ℚ)
    / denominator 8 (w.k+e+l) / 2^192

theorem bill_le {H : EndRate} {n u c : ℕ} {a : Params} {T : Prices} {w : Window}
    (spec : EndSpec H) (ht : WithinTariff n u c T) (hn : n ≤ 28) (hc : c < 2)
    (ha : a.bank.valid) (hw : Valid n w) (i : Bool) (e l : ℕ) (hel : e+l ≤ n-w.k) :
    billTable n c T w i e l ≤ finalTable H n u c w.k a i e l * finalPay a.bank w := by
  have h : w.k+e+l ≤ 28 := by have := hw.1; omega
  unfold billTable finalTable
  rw [div_right_comm,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold contracted
  simp only [Nat.cast_sum,sum_div,sum_mul]
  refine sum_le_sum fun o _ => ?_
  rw [spec.total i o hc h,Nat.cast_sum,sum_mul,sum_mul]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s.val ≤ w.k+e+l
  · rw [Nat.cast_mul,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (fine_upper_price ht hn hs w o)) (by positivity)).trans
        (final_cap ha hw o)) (by positivity)
  simp [spec.support i o s hc h (by omega)]

def finalPage (n u c : ℕ) (T : Prices) :=
  page 8 n u (library 28 8 c) (finePage n (32+c) T) (poolPage n (32+c) T)

def normalizer (u n : ℕ) := Packed.scale u 8 n (2^192)

theorem bill_eq {u n : ℕ} (hu : Width u) {w : Window} (hw : Valid n w)
    (c : ℕ) (T : Prices) (i j : Bool) :
    decode (normalizer u n) (finalPage n u c T).detailed i j w =
      schedule (Fine.grid n u 8 w) (billTable n c T w i) 0 0 := by
  have hd := denPos hu 8
  have len := fineSize u 8 n w hw.1
  rw [← detailEq u 8 n w hd,List.length_map] at len
  rw [← detailEq u 8 n w hd]
  symm
  have := hw.1
  exact branchEq u 8 n w.k (2^192) (detail u 8 n w)
    (contracted (finePage n (32+c) T w) (library 28 8 c w.k i) w.k)
    (billTable n c T w i) hd (by omega) (by
      intro e l _
      unfold billTable
      rw [Nat.cast_pow,Nat.cast_ofNat])

theorem terminal {H : EndRate} {n u c : ℕ} {a : Params} {T : Prices} {C : Cost}
    (spec : EndSpec H) (ht : WithinTariff n u c T) (hu : Width u) (hn : n ≤ 28)
    (hc : c < 2) (ha : a.bank.valid)
    (cert : ∀ i k, k ≤ n → Certified (n-k) u 8 (finalFactors a).val
      (finalTable H n u c k a i) (C i k)) :
    Dominated n (normalizer u n) a.bank C (finalPage n u c T).detailed := by
  intro i j w hw
  rw [bill_eq hu hw,mul_comm]
  exact scheduled_bound (finalFactors a).safe hw (final_pos ha w)
    (weight_pos ha w).le (final_eq a ha w)
    (cert i w.k (by have := hw.1; omega)) (bill_le spec ht hn hc ha hw i)

#print axioms terminal
end Uniform2754.LateProduct
