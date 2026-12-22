import Uniform2754LightTariffTable
import Uniform2754LightDigitDot

/-! UNTESTED. Store the two cold groups side by side in each row,
with no padding beyond the triangle. One reversed product bounds both dots. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reuse WideFinal
open _root_.Uniform2754.LightDigitDot _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2400000

def pairOffset (M i : ℕ) := ∑ a ∈ range i, ((M-a+1) + (M-a+1))

theorem pairOffset_sum (M n : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ range (pairOffset M n), f x) =
      ∑ i ∈ range n, ∑ j ∈ range (M-i+1),
        (f (pairOffset M i+j) + f (pairOffset M i+(M-i+1+j))) := by
  induction n with
  | zero => simp [pairOffset]
  | succ n ih =>
    have step : pairOffset M (n+1) = pairOffset M n + ((M-n+1)+(M-n+1)) := by
      simp only [pairOffset, sum_range_succ]
    rw [step, sum_range_add f, ih, sum_range_succ _ n]
    rw [sum_range_add (fun x => f (pairOffset M n+x)) (M-n+1) (M-n+1),
      sum_add_distrib]

def pairSize (M : ℕ) := pairOffset M (min 25 M+1)

theorem pairSize_pos (M : ℕ) : 0 < pairSize M := by
  unfold pairSize pairOffset
  rw [sum_range_succ]
  omega

def pairProduct (M R : ℕ) (a p : ℕ → ℕ) :=
  _root_.Alias29.Radix.unpack R (_root_.Alias29.Radix.encode R (pairSize M) a * _root_.Alias29.Radix.encode R (pairSize M) (revPrice (pairSize M) p))
    (pairSize M-1)

theorem dotsUpper_le_packed (q : ℕ) (w : Window) (E L : ℕ) (U V : ℕ → ℕ → ℕ)
    (M R C : ℕ) (a p : ℕ → ℕ)
    (size : M = q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x)
    (ha : ∀ x, pairSize M ≤ x → a x = 0) (hp : ∀ x < pairSize M, p x ≤ C)
    (big : (∑ x ∈ range (pairSize M), a x) * C < R)
    (cells : ∀ i < min 25 M+1, ∀ j < M-i+1,
      coldRows q 0 (WideFinal.advance w E L) 0 0 i j * U i j +
      coldRows q 2 (WideFinal.advance w E L) 0 0 i j * V i j ≤
        a (pairOffset M i+j) * p (pairOffset M i+j) +
        a (pairOffset M i+(M-i+1+j)) * p (pairOffset M i+(M-i+1+j))) :
    dotsUpper q w E L U V ≤ pairProduct M R a p * (4096*23120)^(q-w.k-w.x-(E+L)) := by
  unfold dotsUpper pairProduct
  refine Nat.mul_le_mul_right _ ?_
  rw [_root_.Uniform2754.LightDigitDot.extract (pairSize_pos M) a p ha hp big, pairSize, pairOffset_sum, ← size]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => cells i (mem_range.mp hi) j (mem_range.mp hj)

#print axioms dotsUpper_le_packed

/-- Compute the start of a paired row without reducing a finite sum.
The endpoint one past the last row is also valid. -/
theorem pairOffset_closed (M i : ℕ) (hi : i ≤ M+1) :
    pairOffset M i = i * (2*M+3-i) := by
  induction i with
  | zero => simp [pairOffset]
  | succ i ih =>
    have step : pairOffset M (i+1) = pairOffset M i + ((M-i+1) + (M-i+1)) := by
      simp only [pairOffset, sum_range_succ]
    rw [step, ih (by omega)]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i ≤ M by omega)
    subst M
    rw [show i+k-i = k by omega,
        show 2*(i+k)+3-i = i+2*k+3 by omega,
        show 2*(i+k)+3-(i+1) = i+2*k+2 by omega]
    ring

theorem pairSize_closed (M : ℕ) :
    pairSize M = (min 25 M+1) * (2*M+3-(min 25 M+1)) :=
  pairOffset_closed M _ (by omega)

#print axioms pairOffset_closed
#print axioms pairSize_closed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
