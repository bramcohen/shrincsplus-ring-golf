import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A symmetric two-state transfer on a stretch of free choices.
The determinant conditions certify a bound for every interval length. -/
namespace Uniform2754.GapTransfer
noncomputable section

abbrev Pair := ℝ × ℝ

def dot (x y : Pair) : ℝ := x.1 * y.1 + x.2 * y.2

def sq (x : Pair) := dot x x

structure Kernel where
  vacant : ℝ
  cross : ℝ
  marked : ℝ

def Kernel.step (T : Kernel) (x : Pair) : Pair :=
  (T.vacant*x.1 + T.cross*x.2, T.cross*x.1 + T.marked*x.2)

structure Certified (T : Kernel) (F : ℝ) : Prop where
  pos : 0 < F
  vacant : 0 ≤ T.vacant
  marked : 0 ≤ T.marked
  lower : T.cross^2 ≤ T.vacant*T.marked
  first : T.vacant ≤ F
  last : T.marked ≤ F
  upper : T.cross^2 ≤ (F-T.vacant)*(F-T.marked)

private theorem quadratic {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : b^2 ≤ a*c) (x y : ℝ) : 0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  rcases ha.eq_or_lt with h | h
  · have hz : b = 0 := by nlinarith [sq_nonneg b]
    rw [← h,hz]
    simpa using mul_nonneg hc (sq_nonneg y)
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith only [sq_nonneg (a*x+b*y),mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg y)]

variable {T : Kernel} {F : ℝ} (cert : Certified T F)

include cert in
theorem forms (x : Pair) :
    0 ≤ dot x (T.step x) ∧ dot x (T.step x) ≤ F * sq x := by
  have lo := quadratic cert.vacant cert.marked cert.lower x.1 x.2
  have hi := quadratic (sub_nonneg.mpr cert.first) (sub_nonneg.mpr cert.last)
    (b := -T.cross) (by simpa using cert.upper) x.1 x.2
  simp only [sq,dot,Kernel.step]
  constructor <;> nlinarith only [lo,hi]

include cert in
theorem contract (x : Pair) : sq (T.step x) ≤ F^2 * sq x := by
  let y := T.step x
  let u : Pair := (F*x.1+y.1,F*x.2+y.2)
  let v : Pair := (F*x.1-y.1,F*x.2-y.2)
  have hu := (forms cert u).2
  have hv := add_nonneg (mul_nonneg cert.pos.le
    (show 0 ≤ sq v by unfold sq dot; nlinarith [sq_nonneg v.1,sq_nonneg v.2]))
    (forms cert v).1
  have he : 2*F*(F^2 * sq x - sq (T.step x)) =
      (F * sq u - dot u (T.step u)) + (F * sq v + dot v (T.step v)) := by
    simp only [u,v,y,sq,dot,Kernel.step]
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (he.symm ▸ add_nonneg (sub_nonneg.mpr hu) hv) (mul_pos (by norm_num) cert.pos))

#print axioms contract
end
end Uniform2754.GapTransfer
