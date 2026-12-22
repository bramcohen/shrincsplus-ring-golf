import Uniform2754LateWeightedDecompose

/-! Extend the quadratic check at five to each larger count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


namespace Stage
variable {B : Stage} {r R : ℚ} {m x y : ℕ}

theorem Tail.mode (h : B.Tail r R) (hm : (m == 2).toNat ≤ 2*B.p.toNat) (le : x ≤ y) :
    Grows R (B.modeCost m y x) := by
  have g := h.flow hm
  by_cases e : B.t = B.r.last
  · exact (g 0 false B.p false .skip true).congr fun k hk _ _ => (B.cost_last hk e).symm
  have hp : 0 < B.P := phi_pos h.gd.l
  have near := h.toGood.line_nn B.t 2049 9 le
  have far := h.toGood.line_nn B.t 1024 9 le
  have inner := h.toGood.line_nn (B.t+1) 1024 8 le
  have outer := h.toGood.line_nn (B.t+1) 1023 8 le
  have a := (g 0 false B.p false .skip false).add
    ((g 0 false B.p true .skip false).scale (show 0 ≤
      B.P*(B.lineCost B.t 2049 9 y x+B.lineCost B.t 1024 9 y x)/2 by exact div_nonneg (mul_nonneg hp.le (add_nonneg near far)) (by norm_num)))
  have b := a.add ((g 1 false B.p true .join false).scale
    (show 0 ≤ B.lineCost B.t 2049 9 y x/2 by exact div_nonneg near (by norm_num)))
  have c := b.add ((g 0 false true true .leave false).scale (show 0 ≤
    B.P*B.lineCost B.t 1024 9 y x/2^(B.discounted && !B.p).toNat by exact div_nonneg (mul_nonneg hp.le far) (by positivity)))
  have d := c.add ((g 0 true B.p true .skip true).scale (mul_nonneg inner outer))
  exact d.congr fun k hk _ _ => (B.cost_open hk e).symm

def surviving (B : Stage) (y x k i : ℕ) := ((B.atK k).survivor i y).eval x

theorem split_modes (B : Stage) (y x k i : ℕ) :
    B.surviving y x k i = if B.p then
      B.modeCost 0 y x k i + B.modeCost 1 y x k i + B.modeCost 2 y x k i
    else B.modeCost 0 y x k i := by
  unfold surviving survivor modeCost gate
  simp only [atK]
  by_cases test : (B.t == B.r.last && i != k) = true
  · erw [if_pos test]
    simp only [if_pos test,Quad.eval,mul_zero,add_zero,ite_self]
  · erw [if_neg test]
    simp only [if_neg test]
    rw [Quad.eval_sum]
    by_cases e : B.p = true
    · erw [if_pos e,if_pos e]
      simp [List.range_succ,add_assoc]
    · erw [if_neg e,if_neg e]
      simp [List.range_succ]

theorem Tail.full (h : B.Tail r R) (le : x ≤ y) (hk : 5 ≤ B.k) :
    (B.full y).eval x ≤ R^(B.k-5) * ((B.atK 5).full y).eval x := by
  have one := h.mode (m := 0) (by simp) le
  have result : Grows R (B.surviving y x) := by
    cases e : B.p
    · exact one.congr fun k _ i _ => by simp [split_modes,e]
    · have two := h.mode (m := 1) (by simp) le
      have three := h.mode (m := 2) (by simp [e]) le
      exact ((one.add two).add three).congr fun k _ i _ => by simp [split_modes,e]
  rw [eval_full,eval_full]
  exact result B.k hk

#print axioms Tail.full
end Stage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
