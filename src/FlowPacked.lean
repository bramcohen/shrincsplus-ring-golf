import FlowDivide
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

variable (s : ℕ) (hs : 0 < s) (q : ℕ) (seven : Bool) (w : Kernel) (f : ℕ → Curve)
variable (t : Fin 14) (k r n : ℕ) (e : ℕ → ℕ) (m : ℕ) (a : ℕ → ℤ)

def packed (b : Bool) (d : ℕ) :=
  let x := if b then dot a m d else ∑ i ∈ range 256, a i * cents m i
  (if b then down else up) (denominator t k r m).toNat (integerWeight (e t) x) s

private theorem sign {x y : ℤ} {p : ℕ} (hy : 0 < y)
    (h : (0:ℚ) ≤ 2^p*(x:ℚ)/y) : 0 ≤ x := by
  have a := (le_div_iff₀ (show (0:ℚ)<y by exact_mod_cast hy)).mp h
  rw [zero_mul] at a
  have b := nonneg_of_mul_nonneg_right a (by positivity : (0:ℚ)<2^p)
  exact_mod_cast b

theorem packedExact (hm : 52 ≤ m) (h : represents t k r n w a) (b : Bool) (d : ℕ) :
    (canonical s hs q seven (amplified e w) f).shift b t k r n d =
      packed s t k r e m a b d := by
  have hy : 0 < denominator t k r m := by unfold denominator weightBase; positivity
  cases b
  · have u := clearSum t k r n w a e m hm h
    have z := sum_nonneg (s:=range 54) fun d _ => (amplified e w).pos t k r n d
    rw [u] at z
    simp only [canonical,Bool.false_eq_true,if_false,u]
    exact clearDirected s (e t) _ _ hy (sign hy z) false
  · have u := clearEdge t k r n w a e m hm h d
    have z := (amplified e w).pos t k r n d
    rw [u] at z
    simp only [canonical,if_true,u]
    exact clearDirected s (e t) _ _ hy (sign hy z) true

#print axioms packedExact
end
end Short2755.Primary.Trio.Track.Block.Flow
