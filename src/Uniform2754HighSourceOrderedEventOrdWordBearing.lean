import Uniform2754HighSourceOrderedEventOrdWordBack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000
local notation "Z" => Forest.Off
private theorem ratio_mono {p u s m d : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hs : 0 ≤ s) (hu : p ≤ u) (hm : s ≤ m) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    p*(s+d)/(1+p*s) ≤ u*(m+d)/(1+u*m) := by
  have hu0 := h0.trans hu
  have hm0 := hs.trans hm
  have hd' := mul_le_one₀ h1 hd hd1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hs hd)
  have hy := mul_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hm)) (sub_nonneg.mpr hd')
  linarith

private theorem ratio_eq (u m d : ℕ) :
    scaled u*(scaled m+scaled d)/(1+scaled u*scaled m) =
      ((u*(m+d) : ℕ) : ℝ) / ((D^2+u*m : ℕ) : ℝ) := by
  unfold scaled
  push_cast
  have hd := dpos
  field_simp


theorem den_pos (u : Data) (t : ℕ) (b c : Bool) (i : ℕ) : 0 < (u.den t b c i : ℝ) := by
  have hd := dpos
  unfold Data.den
  push_cast
  positivity

variable (w : ℕ → Bool) {u : Data} {p : Forest.FPar} (hrate : Rates u p) (ok : Valid u)
local notation "S" => Forest.SS p w

include hrate ok in
theorem e_bounds_through {t : ℕ} (hl : 2 ≤ t) (ht : t ≤ 45) (x : Z) :
    0 ≤ Forest.eF p w t x ∧
    Forest.eF p w t x ≤ if t < 8 then 1 else (u.num t (w (t-1)) (w t) x.val : ℝ) / (u.den t (w (t-1)) (w t) x.val : ℝ) := by
  have hp := (hrate (t:=t-1) (by omega)).1
  have hs := SS_nonneg w hrate (by omega) (by omega : t ≤ 46) x
  have hd := den_pos u t (w (t-1)) (w t) x.val
  by_cases hr : x.val = root (w (t-1))
  · rw [(root_iff w t x).mpr hr,Forest.eF_root]
    exact ⟨le_rfl,by split <;> positivity⟩
  let d := if side (w (t-1)) x.val then 0 else D
  have hd0 := sc0 d
  have hd1 : scaled d ≤ 1 := by
    have hp' := dpos
    unfold d scaled
    split <;> simp [ne_of_gt hp']
  have he : Forest.eF p w t x =
      Forest.pp p (t-1)*(S t x + scaled d)/(1+Forest.pp p (t-1)*S t x) := by
    rw [Forest.eF,if_neg (mt (root_iff w t x).mp hr)]
    apply congrArg (fun y : ℝ => y / (1 + Forest.pp p (t-1) * S t x))
    rw [SS_step w (p:=p) (by omega) (by omega),if_neg hr]
    simp only [← side_iff w t x]
    have hp' := dpos
    by_cases hw : side (w (t-1)) x.val = true
    · simp [d,hw,scaled,mul_assoc]
    · simp [d,hw,scaled,ne_of_gt hp']
  rw [he]
  have hp0 := hp.1
  constructor
  · positivity
  by_cases hearly : t < 8
  · rw [if_pos hearly]
    rw [div_le_one (by positivity)]
    linarith [mul_le_one₀ hp.2.1 hd0 hd1]
  · rw [if_neg hearly]
    have H := ratio_mono hp.1 hp.2.1 hs hp.2.2 (SS_le w hrate ok (by omega) (by omega : t ≤ 46) x) hd0 hd1
    rw [ratio_eq] at H
    rw [Data.num,if_neg (by simpa using hr)]
    exact H


#print axioms e_bounds_through
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
