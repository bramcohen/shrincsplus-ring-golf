import Uniform2754LateWeightedLinearBill
import Uniform2754LateWeightedEndpoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Uniform2754.EndColumn Finset
open OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
namespace Endpoint

def data (n sz l r a b c : ℕ) : Audit :=
  ⟨2^1152,reversePoly (pairs n) Prod.snd (units n sz) (2^1152) n,l,r,a,b,c⟩

def fee (T : ℚ) (n j : ℕ) := factor T n j / (1024^2 * 2048^n)

theorem fit (k : Fin 3) (n j sz u t l r a b c : ℕ) (T : ℚ)
    (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (hg : degreeScale k.val (j+1) = 1)
    (bound : Fast.Bound (Fast.Factors.ofNum a b c) ⟨Event.width k,n,j⟩ u)
    (pos : 0 < u ∧ 0 < r ∧ 4096 ≤ a ∧ 4096 ≤ b ∧ 4096 ≤ c)
    (small : (∑ i ∈ pairs n, units n sz i) * 9^n < 2^1152)
    (ck : (data n sz l r a b c).check n)
    (nn : 0 ≤ T)
    (pay : fee T n j * Load.unitCap k * (u:ℚ) * r ≤ (t:ℚ) * 2^256 * l) :
    reviewProjected T (fun d => total (grid n) (census k hn hj) k n j d / 2) n j sz ≤
      (t:ℚ) / 2^20 := by
  rw [le_div_iff₀ (by positivity),mul_comm,as_sum]
  refine bound.linear k hn hj lo (data n sz l r a b c) pos.1 pos.2.1 pos.2.2 ck
    (pairs n) Prod.snd (units n sz) ?_ small rfl (fee T n j) ?_
    (price sz (factor T n j)) (coeff_eq k n j sz _ hg) pay
  · intro i hi
    exact Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hi).2)
  · unfold fee factor
    positivity

#print axioms fit
end Endpoint
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
