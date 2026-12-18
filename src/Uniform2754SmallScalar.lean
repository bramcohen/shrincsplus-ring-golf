import Uniform2754SmallQuote
import Uniform2754SmallPotential
namespace Uniform2754.Small
open Finset Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
noncomputable section
set_option maxHeartbeats 2200000

def waived (z : ℕ → ℚ) (fee : ℚ) : Rows :=
  fun t l sw => (if sw then 2 else 1)*(if l=1 then 4 else 1)*z (t+l)*fee

theorem waived_eq (u b : ℕ) (z : ℕ → ℚ) (fee : ℚ) (a q l : ℕ) :
    estimate u b (waived z fee) a q l =
      rFee u b ^ a * 2^q * 4^l * z (a+q+l) * fee := by
  have first : wFee (spikeW a q l)^q * (if spikeW a q l then (2:ℚ) else 1) = 2^q := by
    by_cases e : a=0 ∧ q=1 ∧ l=0
    · obtain ⟨rfl,rfl,rfl⟩ := e; norm_num [wFee,spikeW]
    · simp [wFee,spikeW,e]
  have second : hFee (spikeH l)^l * (if l=1 then (4:ℚ) else 1) = 4^l := by
    by_cases e : l=1
    · subst l; norm_num [hFee,spikeH]
    · simp [hFee,spikeH,e]
  unfold estimate scalar waived
  rw [←first,←second]
  ring

theorem scalar_bill (u b n w h : ℕ) (z : ℕ → ℚ) (fee : ℚ) :
    diagonal n w h (estimate u b (waived z fee)) =
    triple n w h (rFee u b) 2 4 z * fee := by
  rw [← diagonalEq,triple_eq]
  simp only [grouped,waived_eq,sum_mul, mul_assoc]

theorem scalar_price (u b n w h x y N : ℕ) {z : ℕ → ℚ} {d T : ℚ}
    (fit : n+w+h ≤ N) (hr : 0 ≤ rFee u b) (hd : 1 ≤ d)
    (nz : ∀ i, 0 ≤ z i)
    (price : selected (rFee u b) 4 N (h+w) z ≤ T*d^(h+w)) :
    diagonal n w h (estimate u b (waived z ((d^2)^(x+y)*d^h))) ≤ T*factor d x y h w := by
  have nd : 0 ≤ d := by linarith
  rw [scalar_bill,←charge_identity,←mul_assoc T]
  exact mul_le_mul_of_nonneg_right ((overflow (s:=2) (t:=4) (peak:=4) fit hr (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) nz).trans price) (by positivity)

#print axioms scalar_price
end
end Uniform2754.Small
