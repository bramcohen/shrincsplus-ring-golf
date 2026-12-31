import Alias29HeaderBill
import Alias29Tail
namespace Alias29.Header.Price
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000

def raw (k j : ℕ) : ℚ := (ticket j k:ℚ)/2^200 * (guardTop j / (guardBot:ℚ)) * (87/255)
def denom0 : ℕ := 2^360*guardBot*255

theorem rawNN (k j : ℕ) : 0 ≤ raw k j := by unfold raw; positivity

theorem range_sum (a : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n, a j) = ((List.range n).map a).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih]; simp

theorem raw_bound (r : Row) (k j : ℕ) :
    bound r k j * raw k j = (term r k j : ℚ)*87/denom0 := by
  unfold term raw bound denom0
  push_cast
  ring

theorem column_bound (r : Row) (k : ℕ) :
    (∑ j ∈ range 99, bound r k j * raw k j) =
      (((List.range 99).map (term r k)).sum:ℕ)* (87:ℚ)/denom0 := by
  simp_rw [raw_bound]
  rw [← sum_div,← sum_mul,← Nat.cast_sum,range_sum]

theorem one_load (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) (f : ℕ → ℚ)
    (hc : ∀ j, 98 < j → f j ≤ 1)
    (h : ∀ j, j ≤ 98 → f j ≤ raw k j) :
    single (Reweighted.rate V k) f (2^40+r.cap) 0 ≤
      (((List.range 99).map (term r k)).sum:ℕ)* (87:ℚ)/denom0 +
        (14:ℚ)^99/(Nat.factorial 99) := by
  have hp := (Reweighted.control hl hu k).1
  refine (tail _ hp f _ _ _ (by decide) hc).trans (add_le_add ?_ ?_)
  · rw [← column_bound]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hq := phys r hr k j (by omega) hl hu
    have h0 : 0 ≤ prob (2^40+r.cap) (Reweighted.rate V k) j := by
      have a := hp.lo
      have b : 0 ≤ 1-Reweighted.rate V k := by linarith [hp.hi]
      unfold prob
      positivity
    exact (mul_le_mul_of_nonneg_left (h _ (by omega)) h0).trans
      (mul_le_mul_of_nonneg_right hq (rawNN _ _))
  · rw [one_mul]
    have h1 : Reweighted.rate V k ≤ Reweighted.rate Zm k :=
      div_le_div_of_nonneg_left (Reweighted.slotPos k) (by decide +kernel) hl
    have h2 : 2^40+r.cap ≤ 1171273575673 := by
      simp [tightTable] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have h3 : 1171273575673 * Reweighted.rate Zm k ≤ 14 := by fin_cases k <;> decide +kernel
    have h4 := mul_le_mul (Nat.cast_le (α:=ℚ) |>.mpr h2) h1 hp.lo (Nat.cast_nonneg _)
    have h5 : ((2^40+r.cap:ℕ):ℚ)*Reweighted.rate V k ≤ 14 := h4.trans (by norm_num; exact h3)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp.lo)
      h5 99) (by positivity)
def mult (k : ℕ) : ℚ := (count k:ℚ)*tickets k
def factor0 : ℚ := 2^18*accTop*251*10^12 /(2^129*29*2826571050756*250)
def rest : ℚ := (14:ℚ)^99/(Nat.factorial 99)

theorem one_scaled (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) (f : ℕ → ℚ)
    (hc : ∀ j, 98 < j → f j ≤ 1) (h : ∀ j, j ≤ 98 → f j ≤ raw k j) :
    mult k * single (Reweighted.rate V k) f (2^40+r.cap) 0 ≤
      (column r k:ℚ) * 87/denom0 + mult k*rest := by
  refine (mul_le_mul_of_nonneg_left (one_load r hr k hl hu f hc h)
    (show 0 ≤ mult k by unfold mult; positivity)).trans_eq ?_
  unfold mult column rest
  push_cast
  ring

private theorem column_budget (x y z : ℕ)
    (hh : (x+y+z)*2^18*accTop*87*251*10^12 < 145000*billBot) :
    factor0 * (((x:ℚ)+y+z)*87/denom0) ≤ 145000 := by
  have h4 := (Nat.cast_le (α:=ℚ)).mpr hh.le
  unfold billBot at h4
  unfold factor0 denom0
  push_cast at h4 ⊢
  norm_num [accTop,guardBot,D] at h4 ⊢
  linarith only [h4]

private theorem combine (x y z m n l t c : ℚ)
    (h1 : c * ((m+n+l)*t) ≤ 1000)
    (h2 : c * ((x+y+z)*87/denom0) ≤ 145000) :
    c * (((x*87/denom0 + m*t) + (y*87/denom0 + n*t)) + (z*87/denom0 + l*t)) ≤ 146000 := by
  refine le_trans (le_of_eq ?_) ((add_le_add h1 h2).trans (by norm_num))
  ring

theorem aggregate (r : Row) (hr : r ∈ tightTable)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) (f : Fin 3 → ℕ → ℚ)
    (hc : ∀ k j, 98 < j → f k j ≤ 1) (h : ∀ k j, j ≤ 98 → f k j ≤ raw k j) :
    factor0 * (∑ k : Fin 3, mult k * single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) ≤ 146000 := by
  have h1 : factor0 * ((mult 0 + mult 1 + mult 2)*rest) ≤ 1000 := by decide +kernel
  have h3 := column_budget (column r 0) (column r 1) (column r 2) (charge r hr)
  have step0 := one_scaled r hr 0 hl hu (f 0) (hc 0) (h 0)
  have step1 := one_scaled r hr 1 hl hu (f 1) (hc 1) (h 1)
  have step2 := one_scaled r hr 2 hl hu (f 2) (hc 2) (h 2)
  rw [Fin.sum_univ_three]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add step0 step1) step2)
    (show 0 ≤ factor0 by decide +kernel)).trans ?_
  exact combine _ _ _ _ _ _ _ _ h1 h3
#print axioms aggregate
end
end Alias29.Header.Price

-- rss41003
