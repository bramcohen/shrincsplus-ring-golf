import Uniform2754ChainLateProofDpDirectWeights
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Only the degree-dependent part is needed inside the packed product. -/
def scaled (D T top : ℕ) (f : ℕ → ℕ → ℕ) (d e : ℕ) :=
  (D*T)^(top-d) * f d e

def collect (bits top D T : ℕ) (f : ℕ → ℕ → ℕ) :=
  rowWords bits (top+1) (scaled D T top f)

variable {H : Type} [Fintype H] [DecidableEq H]

theorem scaledProduct (bits top n k D T R : ℕ) (ρ : H → Bool → ℕ) (f : ℕ → ℕ → ℕ)
    (size : Fintype.card H ≤ n) (hk : k+top ≤ n)
    (base : countPoint ρ 1 1 < R)
    {cap : ℕ} (hv : ∀ d < top+1, ∀ e < top+1, scaled D T top f d e ≤ cap)
    (small : cap * countPoint ρ 1 1 < 2^bits) :
    D^(n-top) * T^(n-k-top) *
      slice bits ((top+1)*(top+1)-1) (collect bits top D T f *
        countPoint ρ ((2^bits)^(top+2)) ((2^bits)^(top+1))) =
    ∑ d ∈ range (top+1), D^(n-d) * ∑ e ∈ range (d+1),
      unpack R (code ρ n R) (slotIndex n d e) * (T^(n-(k+d))*f d e) := by
  rw [collect, rowProduct _ _ _ _ hv small, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := mem_range.mp hd
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have l := mem_range.mp he
  rw [singleBand ρ size base (by omega) (by omega), scaled, mul_pow,
    show n-d=(n-top)+(top-d) by omega, show n-(k+d)=(n-k-top)+(top-d) by omega,
    pow_add D, pow_add T]
  ring

#print axioms scaledProduct
end
end Uniform2754.DirectKernel
