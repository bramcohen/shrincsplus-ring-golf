import PrefixEight
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000

variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}

def fee (w : Row) := if w.cap = 1024 then firstFee else early131 (Gain.tune w)

theorem numeric (w : Row) (hw : w ∈ tightTable) :
    w.cap ≤ 71761947897 ∧ 0 ≤ fee w ∧
    1/2^367 + 2*(w.cap:ℚ)*(1/2/scale) ≤ (max w.lo (2^48):ℕ)*fee w ∧
    (w ≠ tightG → 2^48 ≤ w.lo ∧ fee w = early131 (Gain.tune w)) := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro h; exact (h rfl).elim
  all_goals intro _; decide +kernel

theorem regular (a : FactorialCount μ q) (w : Row) (hw : w ∈ tightTable)
    (lo : w.lo ≤ q) (big : 2^48 ≤ q) (hi : q ≤ w.hi)
    (z : I → ℚ) (nn : ∀ i, 0 ≤ z i) (avg : μ.ev z ≤ 1/2/scale) :
    μ.ev (terminalCost a.n w z) ≤ q*fee w := by
  let v : ℚ := 1/2^w.k
  have hv : 0 ≤ v := by unfold v; positivity
  have pt (i : I) : terminalCost a.n w z i ≤
      (1+v)^(a.n i)/(1+v)^(w.cap+1) + 2*(w.cap:ℚ)*z i := by
    unfold terminalCost
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (nn _))
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith) h
    next h =>
      apply le_add_of_nonneg_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_not_lt h) (by norm_num)) (nn _)
  apply (mono μ pt).trans
  rw [add,div,mul]
  obtain ⟨_,hf,hc,_⟩ := numeric w hw
  refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_right ?_ hf))
  · exact add_le_add ((div_le_div_of_nonneg_right (a.gen hv) (by positivity)).trans
      (tailBound (checked .equal w hw) hi)) (mul_le_mul_of_nonneg_left avg (by positivity))
  · exact_mod_cast max_le lo big

theorem terminal (a : FactorialCount μ q) (w : Row) (hw : w ∈ tightTable)
    (low : 380688 ≤ q) (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    (z : I → ℚ) (nn : ∀ i, 0 ≤ z i) (unit : ∀ i, z i ≤ 1)
    (avg : μ.ev z ≤ ((min q (2^40) + w.cap : ℕ):ℚ)*16*(1/2/scale)/(2^40+w.cap))
    (large : 2^40 ≤ q → μ.ev z ≤ 1/2/scale) :
    μ.ev (terminalCost a.n w z) ≤ q*fee w := by
  by_cases big : 2^48 ≤ q
  · apply regular a w hw _ big h z nn (large (le_trans (by decide) big))
    rcases l with u|rfl
    · exact u
    · exact le_trans (by decide +kernel) big
  have e : w = tightG := by
    by_contra ne
    exact big (((numeric w hw).2.2.2 ne).1.trans (l.resolve_right ne))
  subst w
  apply short a low (le_of_not_ge big) z nn unit
  have := scale_pos
  rw [Nat.cast_add] at avg
  change μ.ev z ≤ ((min q (2^40):ℕ)+((1024:ℕ):ℚ))*16*(1/2/scale)/(2^40+((1024:ℕ):ℚ)) at avg
  norm_num only [Nat.cast_ofNat] at avg
  apply avg.trans
  gcongr
  exact min_le_left _ _
  decide +kernel
#print axioms terminal
end
end Short2755.Primary.RootGame.PrefixMean
