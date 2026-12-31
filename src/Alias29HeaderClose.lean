import Alias29HeaderWindow
import Alias29HeaderJoin
import Alias29ContactsMixCounts
namespace Alias29.Header.Price
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
open Short2755.Primary.RootGame.Alias29 (Site)
open Short2755.Primary.RootGame.Alias29.PhysicalRanks (mixZero mixOne mixTwo mixThree)

/-- With the selected owner, first direction and target guard start fixed, pay the
joint projected price through load 98. Above it, grant every outcome. -/
abbrev ChoiceAt (k : Fin 3) := Fin (16*2^k.val) × Bool × Site
def conditionalBill (k : Fin 3) (j : ℕ) (w : ChoiceAt k) : ℚ :=
  if j ≤ 98 then priceAt k j w.1 w.2.1 w.2.2 else 1

theorem every (k : Fin 3) (j : ℕ) (w : ChoiceAt k) : conditionalBill k j w ≤ debit k j := by
  unfold conditionalBill debit
  split
  · exact joint k j (by assumption) _ _ _ mixZero mixOne mixTwo mixThree
  · exact le_rfl

def mixture (k : Fin 3) (j : ℕ) (d : ChoiceAt k → ℚ) :=
  ∑ w, d w * conditionalBill k j w
variable (d : ∀ k : Fin 3, ℕ → ChoiceAt k → ℚ)
def TargetLaw := ∀ k j, (∀ w, 0 ≤ d k j w) ∧ ∑ w, d k j w = 1

theorem mix_le (h : TargetLaw d) (k : Fin 3) (j : ℕ) : mixture k j (d k j) ≤ debit k j := by
  refine le_trans (b:=∑ w, d k j w * debit k j) ?_ ?_
  · exact sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (every k j w) ((h k j).1 _))
  · rw [← sum_mul,(h k j).2,one_mul]

def averaged (V : ℚ) (n : ℕ) :=
  ∑ k : Fin 3, mult k * Distinct.single (Reweighted.rate V k) (fun j => mixture k j (d k j)) n 0

theorem physical_total (h : TargetLaw d) {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) (n : ℕ) :
    averaged d V n ≤ total V n := by
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (singleMono _ (Reweighted.control hl hu k).1 (mix_le d h k) n 0) (by unfold mult;positivity)

theorem physical_early (h : TargetLaw d) {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z)
    {q a n : ℕ} (hw : Cases q a n) :
    2*(a:ℚ)*averaged d V n ≤ q*accepted*total V horizon/250 := by
  exact (mul_le_mul_of_nonneg_left (physical_total d h hl hu n) (by positivity)).trans
    (omitted hl hu hw)

theorem physical_charge (h : TargetLaw d) {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z)
    (n : ℕ) (hn : n ≤ horizon) :
    factor0 * averaged d V n ≤ 146000 := by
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
      ≤ q*accepted*146000 := by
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
#print axioms invoice
#print axioms physical_early
#print axioms physical_charge
end
end Alias29.Header.Price

-- rss41003
