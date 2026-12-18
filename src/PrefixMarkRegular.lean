import PrefixLimit
import PrefixUnion
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ} (a : FactorialCount μ q)
    (flag : I → ℕ → Prop)
theorem markRegular (w : Row) (hw : w ∈ tightTable)
    (lo : w.lo ≤ q) (big : 2^48 ≤ q) (hi : q ≤ w.hi)
    (avg : μ.ev (marks flag w.cap) ≤ w.cap*(1/2/scale)) :
    μ.ev (terminalCost a.n w (share a flag)) ≤ q*fee w := by
  let v : ℚ := 1/2^w.k
  have hv : 0 ≤ v := by unfold v; positivity
  have pt (i : I) : terminalCost a.n w (share a flag) i ≤
      (1+v)^(a.n i)/(1+v)^(w.cap+1) + 2*marks flag w.cap i := by
    unfold terminalCost
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (markPos _ _ _))
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith) h
    next h => exact le_add_of_nonneg_of_le (by positivity) (markPaid a flag _ i (by omega))
  apply (mono μ pt).trans
  rw [add,div,mul]
  obtain ⟨_,hf,hc,_⟩ := numeric w hw
  refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_right ?_ hf))
  · exact add_le_add ((div_le_div_of_nonneg_right (a.gen hv) (by positivity)).trans
      (tailBound (checked .equal w hw) hi)) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left avg (by norm_num))
  · exact_mod_cast max_le lo big
#print axioms markRegular
end
end Short2755.Primary.RootGame.PrefixMean
