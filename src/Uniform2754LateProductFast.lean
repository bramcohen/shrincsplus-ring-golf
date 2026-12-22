import Uniform2754LateProductDot
import Uniform2754LateProductFastBound

/-! Transfer the packed estimates to the rational contraction used in Series. -/
namespace Uniform2754.LateProduct.Fast
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

def ValidRates (A : Bank) : Prop :=
  ∀ {u b k d : ℕ} {i : Bool}, Width u → b < 8 → k+d ≤ 28 →
    (b = 0 → i = false ∧ d = 0) → RateOK u b k d i (A u b k d i)

private theorem grouped (u b k e l X P : ℕ) (i : Bool) (C : Bool → ℕ)
    (a : LateProduct.Bank) (hx : a.X = (X:ℚ)/2^22) (hp : a.P = (P:ℚ)/2^22) :
    contraction K u b k i a (fun o s => (Digits.get (2^768) (C o) s : ℚ)/2^212) e l =
    (∑ r ∈ range (4*(k+(e+l)+1)), (count u b k (e+l) e i r:ℚ) *
      future X P C (k+(e+l)) r) / Dot.unit b (k+(e+l)) := by
  unfold contraction
  rw [Nat.add_assoc k e l]
  rw [mul_comm 4 (k+(e+l)+1), chunks _ (k+(e+l)+1) 4]
  congr 1
  simp_rw [sum_comm (s := range 3) (t := range (k+(e+l)+1))]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have div (t : ℕ) (ht : t < 4) : (s*4+t)/4 = s := by omega
  have rem (t : ℕ) (ht : t < 4) : (s*4+t)%4 = t := by omega
  have low (t : ℕ) : (s*4+t)%2 = t%2 := by omega
  simp only [Fintype.sum_bool, sum_range_succ, sum_range_zero, count, future, post,
    hx, hp, premium, Nat.add_sub_cancel_left, low,
    div 0 (by decide), div 1 (by decide), div 2 (by decide), div 3 (by decide),
    rem 0 (by decide), rem 1 (by decide), rem 2 (by decide), rem 3 (by decide)]
  norm_num only [Nat.reduceMod, decide_true, decide_false,
    if_true, if_false, zero_add, Nat.cast_add, read_div, Digits.get, add_mul]
  ring

theorem run_bound {A : Bank} (valid : ValidRates A)
    {n u b k : ℕ} {i : Bool} {X P : ℕ} {C : Bool → ℕ} {W : ℕ}
    (hu : Width u) (hn : n ≤ 28) (hb : b < 8) (pos : 1 ≤ b)
    (ok : run A n u b k i X P C = some W)
    (a : LateProduct.Bank) (hx : a.X = (X:ℚ)/2^22) (hp : a.P = (P:ℚ)/2^22)
    (e l : ℕ) (h : k+e+l ≤ n) :
    contraction K u b k i a (fun o s => (Digits.get (2^768) (C o) s : ℚ)/2^212) e l ≤
      (Digits.get (2^768) W (e+(n-k+1)*l) : ℚ)/2^212 := by
  obtain ⟨fit, eq⟩ := run_get hn ok e l h
  rw [grouped u b k e l X P i C a hx hp, Digits.get, ← read_div, eq]
  exact split_cost (valid hu hb (by omega) (by omega)) (by omega) fit (by omega)

theorem zero_bound {A : Bank} (valid : ValidRates A)
    {n u k X P : ℕ} {C : Bool → ℕ} {W : ℕ}
    (hu : Width u) (hn : n ≤ 28) (hk : k ≤ n) (ok : zero A n u k X P C = some W)
    (a : LateProduct.Bank) (hx : a.X = (X:ℚ)/2^22) (hp : a.P = (P:ℚ)/2^22) :
    contraction K u 0 k false a (fun o s => (Digits.get (2^768) (C o) s : ℚ)/2^212) 0 0 ≤
      (Digits.get (2^768) W 0 : ℚ)/2^212 := by
  unfold zero at ok
  split at ok
  · rename_i hs
    have fit := safe_fits hs le_rfl (hk.trans hn)
    have ha : RateOK u 0 k 0 false (A u 0 k 0 false) :=
      valid hu (by decide) (by omega) (by simp)
    rw [grouped u 0 k 0 0 X P false C a hx hp, ← Option.some.inj ok, Digits.first,
      Nat.mod_eq_of_lt ((entry_small ..).trans_lt (by decide : (2:ℕ)^400 < 2^768))]
    exact split_cost ha (by omega) fit (by decide)
  · contradiction

#print axioms run_bound
#print axioms zero_bound
end Uniform2754.LateProduct.Fast
