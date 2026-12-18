import Alias29DotLimit
namespace Alias29.Integer
open Finset Radix Convolve
open Short2755.Primary.RootGame.Alias29.Reentry (dyad dyadMul dyadCeil ceilUpper)
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000
theorem Tallied.weaken {x : Triple} {n m : ℕ} (h : Tallied x n) (e : n ≤ m) : Tallied x m :=
  ⟨h.1.trans e,h.2.1.trans e,fun j hj => (h.2.2 j hj).trans e⟩
theorem fixedCost (x r : ℕ) : cost ⟨x,0,0⟩ r = dyad x := by
  simp [cost,dyad,readRaw,Radix.field]
theorem fixedTally {x n : ℕ} (h : x ≤ n) : Tallied ⟨x,0,0⟩ n := by
  simp [Tallied,h,Radix.field]
theorem wordLimit {v p a : ℕ} (hv : narrow v) (ha : p*a ≤ 2^216) :
    p*a*(v%B) ≤ 2^456 :=
  (Nat.mul_le_mul ha (show v%B ≤ 2^240 from (hv.2 0 (by decide)).le)).trans (by decide +kernel)
theorem roundedLimit {v p a : ℕ} (hv : narrow v) (ha : p*a ≤ 2^216) :
    ceil (a*p*(v%B)) S ≤ 2^456 := by
  rw [mul_comm a]
  exact (ceilLe _ _ (by decide)).trans (wordLimit hv ha)
theorem roundedCost (v p a : ℕ) :
    dyad p*((a:ℚ)*dyad (v%B)) ≤ dyad (ceil (a*p*(v%B)) S) := by
  refine le_trans (le_of_eq ?_) (dyadCeil _ _ (by decide))
  simp only [dyad,Nat.cast_mul]
  ring
theorem flatEdge {j b s k a c i p : ℕ} {f : ℕ → ℕ} (hf : narrow (f 0))
    (he : k+a+c≥7 ∨ k=0 ∨ i=0) (hp : p*scalar b s k a c i ≤ 2^216) (r : ℕ) :
    Tallied (edge j b s k a c i p f) (2^460) ∧
    dyad p*((scalar b s k a c i:ℚ)*dyad (f 0%B)) ≤ cost (edge j b s k a c i p f) r := by
  simp only [edge,if_pos he,fixedCost]
  exact ⟨fixedTally ((roundedLimit hf hp).trans (by decide +kernel)),roundedCost ..⟩
#print axioms flatEdge
end
end Alias29.Integer
