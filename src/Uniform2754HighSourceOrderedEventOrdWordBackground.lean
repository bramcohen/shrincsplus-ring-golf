import Uniform2754HighSourceOrderedEventOrdWordFee
import Uniform2754HighSourceOrderedEventOrdWordTemplate
import Uniform2754HighSourceOrderedEventOrdWordRates
import Uniform2754HighSourceOrderedEventOrdLocalSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000
local notation "Z" => Forest.Off

private theorem finish_num {u m v k c d : ℕ} (hd : 0 < (d:ℝ))
    (hc : u*m*v*k*1000000 ≤ c*d*D^2*10^12) :
    (u:ℝ)/d * scaled m * scaled v * ((k:ℝ)/10^12) ≤ (c:ℝ)/1000000 := by
  have hD := dpos
  have hh : (u:ℝ)*m*v*k*1000000 ≤ (c:ℝ)*d*D^2*10^12 := by exact_mod_cast hc
  unfold scaled
  field_simp
  linarith

variable (w : ℕ → Bool)

def env (i : Fin 31) :=
  Date.WordRecur.envelope i (.word (w (i.val+10)) (w (i.val+11)))
    (2*parentCC w (i.val+11)-2) (winCC w (i.val+11))

private theorem pos_eq (y n : ℕ) (x : Z) :
    ((y:Z)+n - (-2*x)).val = (y+n+2*x.val)%2049 := by
  rw [← ZMod.val_natCast (n:=2049)]
  push_cast
  simp [sub_eq_add_neg]

theorem cap_eq (i : Fin 31) (x : Z) :
    ((cap (i.val+11) (w (i.val+9)) (w (i.val+10)) (w (i.val+11)) x.val : ℕ) : ℚ) / 1000000 =
      env w i (-2*x) := by
  have hr : (2*parentCC w (i.val+11)-2+34 - (-2*x)).val =
      (X (w (i.val+9)) (w (i.val+10))+34+2*x.val)%2049 := by
    rw [← X_eq]
    simpa using pos_eq (X (w (i.val+9)) (w (i.val+10))) 34 x
  have hw : (winCC w (i.val+11)+1031 - (-2*x)).val =
      (T (w (i.val+10))+1031+2*x.val)%2049 := by
    rw [← T_eq]
    simpa using pos_eq (T (w (i.val+10))) 1031 x
  have hi : (i.val+11 == 11) = (i.val == 0) := by simp
  simp only [cap,env,Date.WordRecur.envelope,hr,hw,hi,
    Date.WordRecur.Input.env,Date.WordRecur.Input.bg,Bool.not_false,Bool.and_true,
    Bool.false_eq_true,if_false,if_true]
  split_ifs <;> rfl

variable {u : Data} {p : Forest.FPar} (hrate : Rates u p) (ok : Valid u)
  (hkRate : ∀ t, u.kap t = price t) (orient : w 9 = true)

include hrate ok hkRate orient in
theorem orphan_envelope (i : Fin 31) (x : Z) :
    0 ≤ Forest.orph p w (i.val+11) x *
      (1+Forest.bb p (i.val+11)) * (kapF i.succ : ℝ) ∧
    Forest.orph p w (i.val+11) x *
      (1+Forest.bb p (i.val+11)) * (kapF i.succ : ℝ) ≤ (env w i (-2*x) : ℝ) := by
  let t := i.val+11
  have h8 : 8 ≤ t := by unfold t; omega
  have ht : t ≤ 41 := by unfold t; omega
  have ho := orphan_bounds w hrate ok h8 (by omega : t ≤ 45) x
  have hc := ok.fits (by unfold t; omega) ht (w (i.val+9)) (w (i.val+10)) (w (i.val+11))
    (by intro he; rw [show i.val+9 = 9 by unfold t at he; omega]; exact orient) (ZMod.val_lt x)
  rw [Data.fits,decide_eq_true_eq,hkRate] at hc
  have hk : (kapF i.succ : ℝ) = (price t : ℝ)/10^12 := by
    unfold kapF
    push_cast
    rfl
  have hv := ((hrate (t:=t) (by omega)).2 h8).2
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums p t).2
  rw [hk,← cap_eq,Rat.cast_div,Rat.cast_natCast]
  simp only [Rat.cast_ofNat]
  exact ⟨mul_nonneg (mul_nonneg ho.1 hb) (by positivity),
    (mul_le_mul_of_nonneg_right (mul_le_mul ho.2 hv hb (ho.1.trans ho.2))
      (by positivity : (0:ℝ) ≤ (price t : ℝ)/10^12)).trans
        (finish_num (den_pos u t _ _ x.val) hc)⟩


#print axioms orphan_envelope
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
