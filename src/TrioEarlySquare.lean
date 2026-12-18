import TrioEarlyFit
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
variable {X I : Type} [Fintype X] [Nonempty X]
theorem productMoment (f g : X → ℚ) (w z : ℚ)
    (hw : 0<w) (hz : 0<z)
    (a : umean X (fun x => (f x)^2) ≤ w^2)
    (b : umean X (fun x => (g x)^2) ≤ z^2) :
    umean X (fun x => f x*g x) ≤ w*z := by
  have pt (x : X) : 2*w*z*(f x*g x) ≤ z^2*f x^2 + w^2*g x^2 := by
    nlinarith only [sq_nonneg (z*f x-w*g x)]
  have h := umean_mono pt
  rw [umean_add,umean_mul_left,umean_mul_left,umean_mul_left] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 2*w*z by positivity)).mp
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left a (sq_nonneg _))
     (mul_le_mul_of_nonneg_left b (sq_nonneg _))).trans (le_of_eq (by ring)))
theorem squareSum (S : Finset I) (f : I → X → ℚ) (w : I → ℚ)
    (pos : ∀ i ∈ S, 0 < w i)
    (h : ∀ i ∈ S, umean X (fun x => (f i x)^2) ≤ (w i)^2) :
    umean X (fun x => (∑ i ∈ S, f i x)^2) ≤ (∑ i ∈ S, w i)^2 := by
  simp only [pow_two,sum_mul,mul_sum,umean_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    productMoment (f j) (f i) _ _ (pos j hj) (pos i hi) (h j hj) (h i hi)
theorem addMoment (f g : X → ℚ) (w z : ℚ)
    (hw : 0<w) (hz : 0<z)
    (a : umean X (fun x => (f x)^2) ≤ w^2)
    (b : umean X (fun x => (g x)^2) ≤ z^2) :
    umean X (fun x => (f x+g x)^2) ≤ (w+z)^2 := by
  have e (a b : ℚ) : (a+b)^2=a^2+2*(a*b)+b^2 := by ring
  simp only [e,umean_add,umean_mul_left]
  exact add_le_add (add_le_add a (mul_le_mul_of_nonneg_left (productMoment f g w z hw hz a b) (by norm_num))) b
theorem commonSecond (S : Finset I) (f : I → X → ℚ) (t : ℚ)
    (h : ∀ i ∈ S, umean X (fun x => (f i x)^2) ≤ t) :
    umean X (fun x => (∑ i ∈ S, f i x)^2) ≤ S.card^2*t := by
  have pt (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      umean X (fun x => f j x*f i x) ≤ t := by
    have rel (x) : 2*(f j x*f i x) ≤ (f i x)^2+(f j x)^2 := by nlinarith only [sq_nonneg (f i x-f j x)]
    have l := umean_mono rel
    rw [umean_mul_left,umean_add] at l
    linarith only [l,h i hi,h j hj]
  simp only [pow_two,sum_mul,mul_sum,umean_sum]
  exact (sum_le_sum fun i hi => sum_le_sum (pt i hi)).trans
    (by simp [nsmul_eq_mul,mul_assoc])
#print axioms squareSum
#print axioms commonSecond
end Early
end Window
end
end Short2755.Primary.TrioCross
