import RootEarlyBind
namespace Short2755.Primary.Flex
open Windows Coverage Credit
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000

theorem saved {w : Row} (hw : w ∈ tightTable) {x : Raw} (h : Bounds w x)
    {p : ℚ} (pay : payAll x ≤ p) :
    total (pad w x) .equal ≤ Alt131.c +
      (cost (target .equal w) .equal - budget w + p)/2^127 := by
  let r := pad w x
  have ha : 0 < acc := by decide +kernel
  have hd := (repricing .equal).1
  have he : acc*r.muLo*2^127 = (t w).m := by
    simp only [r,pad,Joint.pad]
    field_simp
  have hm : (x.norm 0).m ≤ (t w).m := by
    exact h.mean.trans (le_max_left _ _)
  obtain ⟨hlt,hs,hj,hc⟩ := caps w hw
  have hz := h.heavy.1
  have hn := sub_nonneg.mpr (((h.lower.trans h.combined).trans hs))
  have hh := h.heavy.2.trans hm
  have hs2 := pow_le_pow_left₀ hn (sub_le_self _ hz) 2
  have eq : delta r .equal = (shift w - (x.norm 0).h)/2^127 := by
    unfold delta shift base D
    rw [← he]
    change acc*(r.muLo-r.heavyM)-Alt131.c+_ = (_ - acc*r.heavyM*2^127)/_
    ring
  have hp : total r .equal = Alt131.c+
      (payAll x+((t w).m^2/10^6+(shift w-(x.norm 0).h)^2)/(4*d .equal)+
      (x.norm 0).u+(x.norm 0).f)/2^127 := by
    unfold total payAll Shared.payAll
    rw [eq,← he]
    simp only [r,pad,Joint.pad,Raw.norm,D]
    field_simp
    ring
  rw [hp]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := add_le_add (add_le_add (add_le_add pay
    (div_le_div_of_nonneg_right (add_le_add_right hs2 ((t w).m^2/10^6))
      (show 0 ≤ 4*d .equal by positivity))) h.high) h.fire
  apply e.trans
  unfold Shared.t at hc
  linarith only [hc]
#print axioms saved
end Short2755.Primary.Flex

namespace Short2755.Primary.RootGame.Gain
open Windows Coverage Credit RateAudit
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000

theorem survivalAt {w : Row} (hw : 0 < w.lo) {q : ℕ} (lo : w.lo ≤ q)
    (x : ℚ) (a : 0 ≤ x) (b : x ≤ 1/2) (c : (w.lo:ℚ)*x*(1+2*x) ≤ 1) :
    floorQ*q + (1-(1-x)^q) ≤ q*(floorQ+(1-l6 ((w.lo:ℚ)*x*(1+2*x)))/w.lo) := by
  have hy : 0 ≤ (w.lo:ℚ)*x*(1+2*x) := by positivity
  have hl := taylor hy c
  push_cast at hl
  have hh := AltSurv.surv_window (b:=(x:ℝ))
    (by exact_mod_cast a) (by simpa using (Rat.cast_le (K := ℝ)).mpr b) hw lo hl
  rw [mul_add,mul_comm floorQ]
  apply add_le_add le_rfl
  exact_mod_cast hh

variable {I : Type} [Fintype I]
theorem strongAt (t : Tape I) {w : Row} (hw : 0 < w.lo) {q : ℕ} (lo : w.lo ≤ q)
    (b : ℚ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hc : (w.lo:ℚ)*b*(1+2*b) ≤ 1)
    (bound : t.ev t.mx ≤ b+floorQ) :
    t.cost q ≤ q*(floorQ+(1-l6 ((w.lo:ℚ)*b*(1+2*b)))/w.lo) := by
  have hb' : b ≤ 1 := hu.trans (by norm_num)
  let slope : ℚ := q*(1-b)^(q-1)
  have hs : 0 ≤ slope := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hb') _)
  apply le_trans _ (survivalAt hw lo b hb hu hc)
  apply le_trans (t.toLaw.affine _ t.mx (floorQ*q + (1-(1-b)^q)-slope*(b+floorQ)) slope ?_)
  · change _ ≤ floorQ*q + (1-(1-b)^q)
    linarith only [mul_le_mul_of_nonneg_left bound hs]
  intro i
  have fp : 0 ≤ floorQ := by unfold floorQ; positivity
  have z := tangent (t.mx i-floorQ) b (sub_nonneg.mpr (t.low i))
    ((sub_le_self _ fp).trans (t.hi i)) hb hb' q
  unfold slope
  linarith only [z]

theorem composeAt {w : Row} (hw : 0 < w.lo) {q : ℕ} (hq : w.lo ≤ q)
    {t e v u : ℚ} (ht : t ≤ tier*(q*v) + 2/2^160)
    (he : e ≤ q*u) : combined131 q t e ≤ q * (biasFactor *
    (tier*(v+u)+half131+Windows.residual/w.lo)+floorQ/w.lo) := by
  have hpos : 0 < (w.lo : ℚ) := by exact_mod_cast hw
  have hq' : (w.lo : ℚ) ≤ q := by exact_mod_cast hq
  have hr : Windows.residual ≤ q * (Windows.residual / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (Windows.residual / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold Windows.residual; positivity)
  have hf : floorQ ≤ q * (floorQ / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (floorQ / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold floorQ; positivity)
  have hh : t + (tier*e + 1/2^160) + (q*half131 + 1/2^366) + 33/10/2^130 ≤
      q * (tier * (v + u) + half131 + Windows.residual / w.lo) := by
    have ee := mul_le_mul_of_nonneg_left he (show 0 ≤ tier by unfold tier; positivity)
    unfold Windows.residual at hr ⊢
    linarith only [ht,ee,hr]
  have h := add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ biasFactor by unfold biasFactor; positivity)) hf
  unfold combined131 biasFactor at *
  linarith only [h]

#print axioms strongAt
#print axioms composeAt
end Short2755.Primary.RootGame.Gain
