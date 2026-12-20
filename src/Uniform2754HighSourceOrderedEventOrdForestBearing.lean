import Uniform2754HighSourceOrderedEventOrdForestBack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000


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

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

local notation "S" => Forest.SS param b

theorem den_pos (t i : ℕ) : 0 < ((rows h).den t i : ℝ) := by
  have hd := dpos
  unfold Rows.den
  split <;> push_cast <;> positivity

theorem e_bounds_through {t : ℕ} (hl : 2 ≤ t) (ht : t ≤ 45) (x : Z) :
    0 ≤ Forest.eF param b t x ∧
    Forest.eF param b t x ≤ ((rows h).num t x.val : ℝ) / ((rows h).den t x.val : ℝ) := by
  have hp := (rates (t:=t-1) (by omega)).1
  have hs := SS_nonneg h (by omega) (by omega : t ≤ 46) x
  have hd := den_pos h t x.val
  by_cases hr : x.val = (rows h).root t
  · rw [(root_iff h t x).mpr hr,Forest.eF_root]
    exact ⟨le_rfl,div_nonneg (Nat.cast_nonneg _) (by positivity)⟩
  let d := if (rows h).side t x.val then 0 else D
  have hd0 := sc0 d
  have hd1 : scaled d ≤ 1 := by
    have hp' := dpos
    unfold d scaled
    split <;> simp [ne_of_gt hp']
  have he : Forest.eF param b t x =
      Forest.pp param (t-1)*(S t x + scaled d)/(1+Forest.pp param (t-1)*S t x) := by
    rw [Forest.eF,if_neg (mt (root_iff h t x).mp hr)]
    apply congrArg (fun y : ℝ => y / (1 + Forest.pp param (t-1) * S t x))
    rw [SS_step h (by omega) (by omega),if_neg hr]
    simp only [← side_iff h t x]
    have hp' := dpos
    by_cases hw : (rows h).side t x.val = true
    · simp [d,hw,scaled,mul_assoc]
    · simp [d,hw,scaled,ne_of_gt hp']
  rw [he]
  have hp0 := hp.1
  constructor
  · positivity
  by_cases hearly : t < 8
  · rw [Rows.num,if_neg (by simpa using hr),if_pos hearly,Rows.den,if_pos hearly]
    simp only [Nat.cast_one,div_one]
    rw [div_le_one (by positivity)]
    linarith [mul_le_one₀ hp.2.1 hd0 hd1]
  · have H := ratio_mono hp.1 hp.2.1 hs hp.2.2 (SS_le h (by omega) (by omega : t ≤ 46) x) hd0 hd1
    rw [ratio_eq] at H
    rw [Rows.num,if_neg (by simpa using hr),if_neg hearly,Rows.den,if_neg hearly,pp_r]
    exact H

theorem e_bounds {t : ℕ} (hl : 2 ≤ t) (ht : t ≤ 41) (x : Z) :
    0 ≤ Forest.eF param b t x ∧
    Forest.eF param b t x ≤ ((rows h).num t x.val : ℝ) / ((rows h).den t x.val : ℝ) :=
  e_bounds_through h hl (by omega) x

#print axioms e_bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
