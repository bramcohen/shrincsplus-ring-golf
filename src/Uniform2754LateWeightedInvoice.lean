import Uniform2754LateWeightedCensus
import Uniform2754LateWeightedCash
import Uniform2754ChainLateProofGrid

/-! Charge a whole grid to one checked row, including the common
multiplier for all the coefficients in a projected cell. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Uniform2754.EndColumn Finset
namespace Fast

theorem factors_good (D : Audit) (C : ℚ) (hc : 0 ≤ C)
    (hu : 4096 ≤ D.u) (hv : 4096 ≤ D.v) (hw : 4096 ≤ D.w) :
    ((Factors.ofNum D.u D.v D.w).val C).Good := by
  constructor
  · exact hc
  all_goals
    simp only [Factors.val,Factors.ofNum,F.val_divN,F.val_ofN,Nat.cast_ofNat]
    rw [le_div_iff₀ (by norm_num),one_mul]
    exact_mod_cast (by assumption)

theorem Bound.invoice {n j u t : ℕ} (k : Fin 3) (hn : 0 < n) (hj : j < 44)
    (lo : 12 ≤ j) (D : Audit)
    (bound : Bound (Factors.ofNum D.u D.v D.w) ⟨Event.width k,n,j⟩ u)
    (hu : 0 < u) (hr : 0 < D.rhs) (ok : 4096 ≤ D.u ∧ 4096 ≤ D.v ∧ 4096 ≤ D.w)
    (ck : D.check n) (w : Profile → ℚ) (nn : ∀ p ∈ grid n, 0 ≤ w p)
    (x : ℚ) (fit : x * (u:ℚ) * D.rhs ≤ (t:ℚ) * 2^256 * D.lhs)
    (pay : ∀ p ∈ grid n, p.high + p.mid ≤ p.recent →
      w p * Load.unitCap k ≤ x * D.value n p.recent p.high p.mid) :
    ∑ p ∈ grid n, w p * census k hn hj p ≤ (t:ℚ) := by
  let C := (t:ℚ) * 2^256 / u
  have hc : 0 ≤ C := by unfold C; positivity
  refine (bound.census_sum k hn hj lo (grid n) w nn C
    (factors_good D C hc ok.1 ok.2.1 ok.2.2) ?_).trans ?_
  · intro p hp h
    obtain ⟨⟨a,b,z⟩,e,rfl⟩ := mem_image.mp hp
    simp only [mem_product,mem_range] at e
    have r := D.rational ck (Nat.le_of_lt_succ e.1) e.2.1 e.2.2 h hr
    refine (pay _ hp h).trans ((D.pay hu hr fit _).trans ?_)
    simpa only [Factors.ofNum,F.val_divN,F.val_ofN,Nat.cast_ofNat,mul_assoc,C] using
      mul_le_mul_of_nonneg_left r hc
  · unfold C
    have : (0:ℚ) < u := by exact_mod_cast hu
    exact le_of_eq (by field_simp)

#print axioms Bound.invoice
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
