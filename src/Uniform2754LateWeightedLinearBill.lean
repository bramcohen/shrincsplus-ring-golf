import Uniform2754LateWeightedInvoice
import Uniform2754LateWeightedCharges

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Uniform2754.EndColumn Finset
namespace Fast

theorem Bound.linear {I : Type} {n j u t : ℕ} (k : Fin 3) (hn : 0 < n) (hj : j < 44)
    (lo : 12 ≤ j) (D : Audit)
    (bound : Bound (Factors.ofNum D.u D.v D.w) ⟨Event.width k,n,j⟩ u)
    (hu : 0 < u) (hr : 0 < D.rhs) (ok : 4096 ≤ D.u ∧ 4096 ≤ D.v ∧ 4096 ≤ D.w)
    (ck : D.check n) (S : Finset I) (d f : I → ℕ) (deg : ∀ i ∈ S, d i ≤ n)
    (small : (∑ i ∈ S, f i) * 9^n < D.base)
    (pack : D.packed = reversePoly S d f D.base n)
    (fee : ℚ) (nn : 0 ≤ fee) (cost : I → ℚ)
    (coeff : ∀ i ∈ S, cost i * 2 * (degreeScale k.val (j+1) / 2048)^(d i) *
      ((d i).factorial:ℚ) = fee * f i)
    (fit : fee * Load.unitCap k * (u:ℚ) * D.rhs ≤ (t:ℚ) * 2^256 * D.lhs) :
    ∑ i ∈ S, cost i * total (grid n) (census k hn hj) k n j (d i) ≤ (t:ℚ) := by
  rw [charge_eq S d f k n j fee cost _ coeff]
  refine bound.invoice k hn hj lo D hu hr ok ck _ ?_ _ fit ?_
  · intro p _
    rw [charge_value S d f n fee D deg small pack p]
    positivity
  · intro p _ _
    rw [charge_value S d f n fee D deg small pack p,mul_right_comm]

#print axioms Bound.linear
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
