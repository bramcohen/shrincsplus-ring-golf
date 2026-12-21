import Uniform2754HighSourceOrderedEventOrdGapKernel

/-! The two ends of a free edge can have different prices.
Check an upper bound on the squared norm of the edge matrix
using the trace and determinant of its Gram matrix. -/
namespace Uniform2754.GapTransfer
noncomputable section

structure Link where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  price : ℝ

namespace Link

variable (e : Link)

def act (x : Pair) : Pair := (e.a*x.1+e.b*x.2,e.c*x.1+e.d*x.2)

def trace := e.a^2+e.b^2+e.c^2+e.d^2

def det := e.a*e.d-e.b*e.c

def valid (left : ℝ) : Prop :=
  0 ≤ e.price ∧ ∃ m, m ≤ left*e.price ∧ e.trace ≤ 2*m ∧ 0 ≤ m*(m-e.trace)+e.det^2

theorem gram (left : ℝ) (h : e.valid left) (x : Pair) :
    sq (e.act x) ≤ left*e.price*sq x := by
  obtain ⟨_,m,hm,ht,hd⟩ := h
  let u := m-(e.a^2+e.c^2)
  let v := m-(e.b^2+e.d^2)
  let w := -(e.a*e.b+e.c*e.d)
  have hs : 0 ≤ u+v := by unfold u v; unfold trace at ht; linarith
  have hp : w^2 ≤ u*v := by
    unfold u v w
    unfold trace det at hd
    nlinarith only [hd]
  have hu : 0 ≤ u := by
    by_contra! hn
    have hv : 0 < v := by linarith
    exact (mul_neg_of_neg_of_pos hn hv).not_ge ((sq_nonneg w).trans hp)
  have hv : 0 ≤ v := by
    by_contra! hn
    have hx : 0 < u := by linarith
    exact (mul_neg_of_pos_of_neg hx hn).not_ge ((sq_nonneg w).trans hp)
  have hq := quadratic hu hv hp x.1 x.2
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (show 0 ≤ sq x by
    unfold sq dot
    nlinarith [sq_nonneg x.1,sq_nonneg x.2]))
  unfold u v w at hq
  simp only [sq,dot,act]
  nlinarith only [hq]

end Link

#print axioms Link.gram
end
end Uniform2754.GapTransfer
