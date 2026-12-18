import Uniform2754SmallOverflow
import Uniform2754ChainHistoryGroupStep
namespace Uniform2754.Small
open Finset Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
noncomputable section
set_option maxHeartbeats 2200000

def exceptional (z : ℚ) (a q l : ℕ) := if a=0 ∧ q=1 ∧ l=0 then z else 0

theorem exception (n w h : ℕ) (z : ℚ) :
    grouped n w h (exceptional z) = w*z := by
  unfold grouped
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    cases w with
    | zero => simp [exceptional]
    | succ w =>
      rw [sum_eq_single_of_mem 1 (by simp)]
      · rw [sum_eq_single_of_mem 0 (by simp)]
        · simp [exceptional]
        · intro l _ hl; simp [exceptional,hl]
      · intro q _ hq; simp [exceptional,hq]
  · intro a _ ha; simp [exceptional,ha]

theorem grouped_add (n w h : ℕ) (f g : ℕ → ℕ → ℕ → ℚ) :
    grouped n w h (fun a q l => f a q l + g a q l) =
    grouped n w h f + grouped n w h g := by
  simp only [grouped, mul_add, sum_add_distrib]

theorem grouped_mono {n w h : ℕ} {f g : ℕ → ℕ → ℕ → ℚ}
    (e : ∀ a ≤ n, ∀ q ≤ w, ∀ l ≤ h, f a q l ≤ g a q l) :
    grouped n w h f ≤ grouped n w h g := by
  unfold grouped
  refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
        (e a ?_ q ?_ l ?_) (by positivity)) (by positivity)) (by positivity)
  all_goals simp only [mem_range] at *; omega

def basic (r : ℚ) (P : ℕ → ℕ → ℚ) (a q l : ℕ) := r^a * 2^q * P l (a+q)

theorem basic_eq (n w h : ℕ) (r : ℚ) (P : ℕ → ℕ → ℚ) :
    grouped n w h (basic r P) =
    ∑ l ∈ range (h+1), (h.choose l:ℚ)*selected r 2 (n+w) w (P l) := by
  simp only [grouped, basic, selected, coeff,Nat.add_sub_cancel, mul_sum]
  rw [sum_comm,sum_comm (s:=range (h+1))]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro a _
  rw [Nat.add_comm q a]
  ring

def localPrice (R : Rows) (l t : ℕ) := hFee (spikeH l)^l * R t l false
def delta (R : Rows) := R 1 0 true - 2*R 1 0 false

theorem estimate_eq (u b : ℕ) (R : Rows) :
    estimate u b R = fun a q l =>
      basic (rFee u b) (localPrice R) a q l + exceptional (delta R) a q l := by
  funext a q l
  by_cases c : a=0 ∧ q=1 ∧ l=0
  · obtain ⟨rfl,rfl,rfl⟩ := c
    simp [estimate,scalar,wFee,spikeW,exceptional,basic,delta,localPrice]
  · simp [estimate,scalar,wFee,spikeW,c,exceptional,basic,localPrice,mul_assoc]

#print axioms basic_eq
#print axioms estimate_eq
#print axioms exception
end
end Uniform2754.Small
