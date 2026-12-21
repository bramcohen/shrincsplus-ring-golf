import Uniform2754LateWeightedQuadratic

/-! A constant-size check for the exponential envelope at every pool size. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Quad

def add (q p : Quad) : Quad := ⟨q.a+p.a,q.b+p.b,q.c+p.c⟩

def scale (t : ℚ) (q : Quad) : Quad := ⟨t*q.a,t*q.b,t*q.c⟩

def product (a b c d : ℚ) : Quad := ⟨a*c,a*d+b*c,b*d⟩

def reserve (t d : ℚ) (q : Quad) : Quad :=
  ⟨t-q.a,t*(d-d^2/2)-q.b,t*d^2/2-q.c⟩

theorem eval_add (q p : Quad) (x : ℚ) :
    (q.add p).eval x = q.eval x + p.eval x := by
  unfold add eval
  ring

theorem eval_scale (t : ℚ) (q : Quad) (x : ℚ) :
    (scale t q).eval x = t * q.eval x := by
  unfold scale eval
  ring

theorem eval_product (a b c d x : ℚ) :
    (product a b c d).eval x = (a+x*b)*(c+x*d) := by
  unfold product eval
  ring

theorem eval_reserve (t d : ℚ) (q : Quad) (x : ℚ) :
    (reserve t d q).eval x = t * lower x d - q.eval x := by
  unfold reserve eval lower
  ring

theorem pay (q : Quad) {n i : ℕ} {t d : ℚ} (nn : 0 ≤ t) (pos : 0 ≤ d)
    (ok : (reserve t d q).Check n i) (x : ℕ) (le : x ≤ n) :
    q.eval x ≤ t * (1+d)^x := by
  have a := sound _ _ _ ok x le
  rw [eval_reserve] at a
  exact (sub_nonneg.mp a).trans (mul_le_mul_of_nonneg_left (lower_le d pos x) nn)

theorem capped (q : Quad) {n i : ℕ} {t d v : ℚ} (nn : 0 ≤ t) (pos : 0 ≤ d)
    (ok : (reserve t d q).Check n i) (x : ℕ) (hv : 0 ≤ v) :
    v^x * q.eval (min x n : ℕ) ≤ (v*(1+d))^x * t := by
  have h := pay q nn pos ok (min x n) (min_le_right _ _)
  have h' := pow_le_pow_right₀ (by linarith : 1 ≤ 1+d) (min_le_left x n)
  rw [mul_pow,mul_assoc,mul_comm _ t]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h' nn)) (by positivity)

#print axioms capped
end Quad
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
