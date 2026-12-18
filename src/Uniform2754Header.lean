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
def accepted : ℚ := (accTop:ℚ)/2^256
def factor0 : ℚ := 2^18*accTop*251*10^12 /(2^129*29*2826571050756*250)

theorem normalize : accepted = Short2755.Primary.RootGame.Alias29.Draw2754.acceptance ∧
    factor0 = Short2755.Primary.RootGame.Alias29.Draw2754.ratio * Price.factor0 := by decide +kernel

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
theorem total_le {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    factor0 * total V horizon ≤ 157892 := by
  have h0 : tightO ∈ tightTable := by simp [tightTable]
  exact aggregate tightO h0 hl hu debit
    (fun _ _ h => (if_neg (not_le.mpr h)).le) (fun _ _ h => (if_pos h).le)

theorem comparison {q a n : ℕ} (hw : Cases q a n) :
    500*(a:ℚ)*n ≤ q*accepted*horizon := by
  rcases hw with ⟨hn,⟨ha,hq⟩|⟨ha,hq⟩⟩
  · have u : (a:ℚ) ≤ 1024 := by exact_mod_cast ha
    have v : (n:ℚ) ≤ 8*q := by exact_mod_cast hq
    have b : (500:ℚ)*1024*8 ≤ accepted*horizon := by decide +kernel
    refine (mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℚ) ≤ 500)) v
      (by positivity) (by norm_num)).trans ?_
    linear_combination (q:ℚ)*b
  · have u : (a:ℚ) ≤ 71761947897 := by exact_mod_cast ha
    have v : (2:ℚ)^80 ≤ q := by exact_mod_cast hq
    have b : (500:ℚ)*71761947897 ≤ 2^80*accepted := by decide +kernel
    exact mul_le_mul (((mul_le_mul_of_nonneg_left u (by norm_num : (0:ℚ) ≤ 500)).trans b).trans
      (mul_le_mul_of_nonneg_right v (by decide +kernel : 0 ≤ accepted)))
      (Nat.cast_le.mpr hn) (by positivity) (mul_nonneg (by positivity) (by decide +kernel))

theorem omitted {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) {q a n : ℕ} (hw : Cases q a n) :
    2*(a:ℚ)*total V n ≤ q*accepted*total V horizon/250 := by
  have c := comparison hw
  have h := total_early hl hu n hw.1
  have r := total_nn hl hu horizon
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < horizon by decide +kernel)
  linear_combination 2*(a:ℚ)*h + total V horizon/250*c
variable (d : ∀ k : Fin 3, ℕ → ChoiceAt k → ℚ)
theorem physical_early (h : TargetLaw d) {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z)
    {q a n : ℕ} (hw : Cases q a n) :
    2*(a:ℚ)*averaged d V n ≤ q*accepted*total V horizon/250 := by
  exact (mul_le_mul_of_nonneg_left (physical_total d h hl hu n) (by positivity)).trans
    (omitted hl hu hw)

theorem physical_charge (h : TargetLaw d) {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z)
    (n : ℕ) (hn : n ≤ horizon) :
    factor0 * averaged d V n ≤ 157892 := by
  have hh := total_early hl hu n hn
  have hh' : total V n ≤ total V horizon := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < horizon by decide +kernel)
    exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (total_nn hl hu _))
  exact (mul_le_mul_of_nonneg_left ((physical_total d h hl hu n).trans hh')
    (by decide +kernel : 0 ≤ factor0)).trans (total_le hl hu)
/-- The main and omitted terms can use different laws for the target. -/
theorem invoice (h : TargetLaw d) (e : ∀ k : Fin 3, ℕ → ChoiceAt k → ℚ)
    (he : TargetLaw e) {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z)
    {q a n m : ℕ} (hw : Cases q a n) (hm : m ≤ horizon) :
    factor0 * (250/251) * (q*accepted*averaged d V m + 2*(a:ℚ)*averaged e V n)
      ≤ q*accepted*157892 := by
  have hm' : averaged d V m ≤ total V horizon := by
    refine (physical_total d h hl hu m).trans ?_
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < horizon by decide +kernel)
    exact (total_early hl hu m hm).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (total_nn hl hu _))
  have ha := physical_early e he hl hu hw
  have k : 0 ≤ accepted := by decide +kernel
  have l : 0 ≤ factor0 := by decide +kernel
  have r := total_le hl hu
  linear_combination (factor0*(250/251)*(q:ℚ)*accepted)*hm' +
    (factor0*(250/251))*ha + ((q:ℚ)*accepted)*r

theorem budget : (157892:ℚ)*250/(251*10^12) ≤ 1/10^6 := by decide +kernel
#print axioms normalize
#print axioms aggregate
#print axioms invoice
end
end Alias29.Header.Price.U2754
