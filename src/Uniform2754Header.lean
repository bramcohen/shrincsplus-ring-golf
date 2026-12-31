import Alias29HeaderClose
import Uniform2754DrawPrice
namespace Alias29.Header.Price.U2754
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 100000
def accTop := 2826625351680 * 2^52 * 255^15 * 16773 * 4379
def factor0 : ℚ := 2^18*accTop*251*10^12 /(2^129*29*2826571050756*250)
def billTop (r : Row) := (column r 0 + column r 1 + column r 2)*2^18*accTop*87*251*10^12
theorem charge (r : Row) (hr : r ∈ tightTable) : billTop r < 157349*billBot := by
 simp [tightTable] at hr
 rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem column_budget (x y z : ℕ)
  (hh : (x+y+z)*2^18*accTop*87*251*10^12 < 157349*billBot) :
  factor0 * (((x:ℚ)+y+z)*87/denom0) ≤ 157349 := by
 have h4 := (Nat.cast_le (α:=ℚ)).mpr hh.le
 unfold billBot at h4
 unfold factor0 denom0
 push_cast at h4 ⊢
 norm_num [accTop,guardBot,D] at h4 ⊢
 linarith only [h4]
private theorem combine (x y z m n l t c : ℚ)
  (h1 : c * ((m+n+l)*t) ≤ 543)
  (h2 : c * ((x+y+z)*87/denom0) ≤ 157349) :
  c * (((x*87/denom0 + m*t) + (y*87/denom0 + n*t)) + (z*87/denom0 + l*t)) ≤ 157892 := by
 refine le_trans (le_of_eq ?_) ((add_le_add h1 h2).trans (by norm_num))
 ring
theorem aggregate (r : Row) (hr : r ∈ tightTable)
  {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) (f : Fin 3 → ℕ → ℚ)
  (hc : ∀ k j, 98 < j → f k j ≤ 1) (h : ∀ k j, j ≤ 98 → f k j ≤ raw k j) :
  factor0 * (∑ k : Fin 3, mult k * Distinct.single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) ≤ 157892 := by
 have h1 : factor0 * ((mult 0 + mult 1 + mult 2)*rest) ≤ 543 := by decide +kernel
 have h3 := column_budget (column r 0) (column r 1) (column r 2) (charge r hr)
 have step0 := one_scaled r hr 0 hl hu (f 0) (hc 0) (h 0)
 have step1 := one_scaled r hr 1 hl hu (f 1) (hc 1) (h 1)
 have step2 := one_scaled r hr 2 hl hu (f 2) (hc 2) (h 2)
 rw [Fin.sum_univ_three]
 refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add step0 step1) step2)
  (show 0 ≤ factor0 by decide +kernel)).trans ?_
 exact combine _ _ _ _ _ _ _ _ h1 h3
variable (d : ∀ k : Fin 3, ℕ → ChoiceAt k → ℚ)
#print axioms aggregate
end
end Alias29.Header.Price.U2754
