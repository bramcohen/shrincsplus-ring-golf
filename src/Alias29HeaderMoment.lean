import Alias29HeaderExp
import Alias29HeaderWitness
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem scale (q b : ℕ) : g q b = lateCap (weight q) b := by
  unfold g lateCap
  simp only [sum_range_succ,sum_range_zero]
  rfl

theorem means (q b : ℕ) : m q b = 66*b*weight q 6 +
    ∑ k ∈ range 5, weight q (7+k)*(b*2^(k+7)) := by
  unfold m
  simp only [sum_range_succ,sum_range_zero]
  change b * (66*weight q 6 + 2^7*weight q 7 + 2^8*weight q 8 + 2^9*weight q 9 +
    2^10*weight q 10 + 2^11*weight q 11) = _
  ring

def supplement (q b t : ℕ) : ℕ :=
    expU q t (g q b)*extra q b t + expU q t (lim q b)*fringe q b t

theorem budget {q b u t : ℕ} (hq : 0 < weight q 6) (hu : u ∣ R) (hu' : 0 < u) :
    (((u-1:ℕ):ℝ)/u) + ((expU q t (lim q b):ℝ)/R-1) *
      (m q b:ℝ) / (2048*(lim q b:ℝ)) + (supplement q b t:ℝ)/(2048*R^2)
      ≤ (B q u b t:ℝ)/R := by
  have hl : 0 < lim q b := by unfold lim; omega
  have hR : (0:ℝ) < R := by unfold R; positivity
  have hr : 0 < R := by decide
  let l := expU q t (lim q b)
  have h0 : R ≤ l := by
    have h := le_trans (one_le_pow₀ (ge q t)) (exp_upper hq t (lim q b))
    rw [le_div_iff₀ hR,one_mul] at h
    exact_mod_cast h
  have e0 := Nat.div_mul_cancel (dvd_mul_of_dvd_right hu (u-1))
  have e : ((((u-1)*R/u:ℕ):ℝ)/R) = (((u-1:ℕ):ℝ)/u) := by
    rw [div_eq_div_iff hR.ne' (by positivity)]
    exact_mod_cast e0
  have z := ceilReal (x:=(l-R)*m q b) (y:=2048*lim q b) (by omega)
  have v := ceilReal (x:=supplement q b t) (y:=2048*R) (by omega)
  simp only [Nat.cast_mul,Nat.cast_sub h0,Nat.cast_ofNat] at z v
  unfold B
  simp only [Nat.cast_add,add_div]
  rw [e]
  apply add_le_add (add_le_add le_rfl ?_) ?_
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right z hR.le)
    unfold l
    field_simp
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right v hR.le)
    ring

theorem exponential_extra {q : ℕ} (hq : 0 < weight q 6) (t v : ℕ) :
    (base q t)^v - 1 ≤ ((expU q t v-R:ℕ):ℝ)/R := by
  have hr : (0:ℝ) < R := by unfold R; positivity
  have he := exp_upper hq t v
  have h := le_trans (one_le_pow₀ (ge q t)) he
  rw [le_div_iff₀ hr,one_mul] at h
  rw [Nat.cast_sub (show R ≤ expU q t v by exact_mod_cast h),sub_div,div_self hr.ne']
  linarith
end
end Alias29.Header.Price
