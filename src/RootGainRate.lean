import RootEarlyBind
namespace Short2755.Primary.Flex
open Windows Coverage Credit
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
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
