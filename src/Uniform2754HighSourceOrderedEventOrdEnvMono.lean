import Mathlib
/-!
Monotonicity of the charge recursions (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names, imports Mathlib only.
The all-paths bound for the single-pair total replaces every path-dependent potential by a pointwise larger one; these are the steps that let it do so:
`env_prod_mono` the kid product `(1 + p x0)(1 + p x1)`; `env_pair_mono` the pair term `x0 y1 + x1 y0`; `env_link_mono` one link of the lineage recursion
`p (n0 F1 + n1 F0) + p p (a0 c1 + a1 c0)`; `env_sum_mono` sums over a finset of sites; `env_max_mono` a maximum over bit choices.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

theorem env_prod_mono {p x0 x1 y0 y1 : ℝ} (hp : 0 ≤ p) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1)
    (h0' : x0 ≤ y0) (h1' : x1 ≤ y1) : (1 + p * x0) * (1 + p * x1) ≤ (1 + p * y0) * (1 + p * y1) := by
  apply mul_le_mul
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith [h0.trans h0']

theorem env_pair_mono {x0 x1 y0 y1 z0 z1 w0 w1 : ℝ} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1)
    (h0 : x0 ≤ y0) (h1 : x1 ≤ y1) (h2 : z0 ≤ w0) (h3 : z1 ≤ w1) :
    x0 * z1 + x1 * z0 ≤ y0 * w1 + y1 * w0 := by
  have a1 : x0 * z1 ≤ y0 * w1 := mul_le_mul h0 h3 hz1 (hx0.trans h0)
  have a2 : x1 * z0 ≤ y1 * w0 := mul_le_mul h1 h2 hz0 (hx1.trans h1)
  linarith

theorem env_link_mono {p n0 n1 m0 m1 F0 F1 G0 G1 a0 a1 c0 c1 e0 e1 d0 d1 : ℝ} (hp : 0 ≤ p)
    (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hF0 : 0 ≤ F0) (hF1 : 0 ≤ F1)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (h1 : n0 ≤ m0) (h2 : n1 ≤ m1) (h3 : F0 ≤ G0) (h4 : F1 ≤ G1)
    (h5 : a0 ≤ e0) (h6 : a1 ≤ e1) (h7 : c0 ≤ d0) (h8 : c1 ≤ d1) :
    p * (n0 * F1 + n1 * F0) + p * p * (a0 * c1 + a1 * c0) ≤
      p * (m0 * G1 + m1 * G0) + p * p * (e0 * d1 + e1 * d0) := by
  have t1 : n0 * F1 + n1 * F0 ≤ m0 * G1 + m1 * G0 := env_pair_mono hn0 hn1 hF0 hF1 h1 h2 h3 h4
  have t2 : a0 * c1 + a1 * c0 ≤ e0 * d1 + e1 * d0 := env_pair_mono ha0 ha1 hc0 hc1 h5 h6 h7 h8
  have := mul_le_mul_of_nonneg_left t1 hp
  have := mul_le_mul_of_nonneg_left t2 (mul_nonneg hp hp)
  linarith

theorem env_sum_mono {ι : Type*} (S : Finset ι) {f g : ι → ℝ} (h : ∀ i ∈ S, f i ≤ g i) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i := Finset.sum_le_sum h

theorem env_max_mono {x y : ℝ} (u v : ℝ) (hx : x ≤ u) (hy : y ≤ v) : max x y ≤ max u v :=
  max_le_max hx hy

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
