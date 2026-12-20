import Uniform2754LateWeightedLinearBill
import Uniform2754LateWeightedLateRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Uniform2754.EndColumn Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
namespace LateRow
open scoped Classical

def data (j : Fin 44) (n h l r a b c : ℕ) : Audit :=
  ⟨2^1152,reversePoly (pairs n h) (deg h) (units j n h) (2^1152) n,l,r,a,b,c⟩

def fee (T : ℚ) (n j : ℕ) := factor T n j / (1024^2 * 2048^n)

theorem fit (k : Fin 3) (j : Fin 44) (n h u t l r a b c : ℕ) (T : ℚ)
    (hn : 0 < n) (lo : 12 ≤ j.val) (hg : degreeScale k.val (j.val+1) = 1)
    (bound : Fast.Bound (Fast.Factors.ofNum a b c) ⟨Event.width k,n,j.val⟩ u)
    (pos : 0 < u ∧ 0 < r ∧ 4096 ≤ a ∧ 4096 ≤ b ∧ 4096 ≤ c)
    (small : (∑ i ∈ pairs n h, units j n h i) * 9^n < 2^1152)
    (ck : (data j n h l r a b c).check n)
    (nn : 0 ≤ T)
    (pay : fee T n j.val * Load.unitCap k * (u:ℚ) * r ≤ (t:ℚ) * 2^256 * l) :
    T * ∑ m : Fin 9, (if _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ordered j m then 0 else projectedBill n j.val h m
      (total (grid n) (census k hn j.isLt) k n j.val)) ≤ (t:ℚ) := by
  rw [as_sum]
  refine bound.linear k hn j.isLt lo (data j n h l r a b c) pos.1 pos.2.1 pos.2.2 ck
    (pairs n h) (deg h) (units j n h) (deg_le n h) small rfl (fee T n j.val) ?_
    (price j h (factor T n j.val)) (coeff_eq k n h j _ hg) pay
  unfold fee factor leafFactor
  positivity

#print axioms fit
end LateRow
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
