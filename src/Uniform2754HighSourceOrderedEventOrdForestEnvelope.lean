import Uniform2754HighSourceOrderedEventOrdForestCap
import Uniform2754HighSourceOrderedEventOrdForestForward
import Uniform2754HighSourceOrderedEventOrdForestAgree
import Uniform2754HighSourceOrderedEventOrdLocalSlice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000


private theorem finish_num {u m v k c d : ℕ} (hd : 0 < (d:ℝ))
    (hc : u*m*v*k*1000000 ≤ c*d*D^2*10^12) :
    (u:ℝ)/d * scaled m * scaled v * ((k:ℝ)/10^12) ≤ (c:ℝ)/1000000 := by
  have hD := dpos
  have hh : (u:ℝ)*m*v*k*1000000 ≤ (c:ℝ)*d*D^2*10^12 := by exact_mod_cast hc
  unfold scaled
  field_simp
  linarith

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off


def env (i : Fin 31) :=
  Date.Recur.envelope i h (2*parentCC h (i.val+11)-2) (winCC h (i.val+11))

theorem orphan_envelope (i : Fin 31) (x : Z) :
    0 ≤ Forest.orph param b (i.val+11) x *
      (1+Forest.bb param (i.val+11)) * (kapF i.succ : ℝ) ∧
    Forest.orph param b (i.val+11) x *
      (1+Forest.bb param (i.val+11)) * (kapF i.succ : ℝ) ≤ (env h i (-2*x) : ℝ) := by
  let t := i.val+11
  have h8 : 8 ≤ t := by unfold t; omega
  have ht : t ≤ 41 := by unfold t; omega
  have ho := orphan_bounds h (by omega) ht x
  have hc := (check_at h (by omega) (by omega : t ≤ 45) x).2.2 (by unfold t; omega) ht
  rw [Rows.fits,decide_eq_true_eq,kk_r,bb_r] at hc
  have hk : (kapF i.succ : ℝ) = (kRate t : ℝ)/10^12 := by
    unfold kapF
    push_cast
    rfl
  have hv := ((rates (t:=t) (by omega)).2 h8).2
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums t).2
  rw [hk,env,← cap_eq,Rat.cast_div,Rat.cast_natCast]
  simp only [Rat.cast_ofNat]
  exact ⟨mul_nonneg (mul_nonneg ho.1 hb) (by positivity),
    (mul_le_mul_of_nonneg_right (mul_le_mul ho.2 hv hb (ho.1.trans ho.2))
      (by positivity : (0:ℝ) ≤ (kRate t : ℝ)/10^12)).trans
        (finish_num (den_pos h t x.val) hc)⟩

def density (i : Fin 31) (z : Site) :=
  Forest.orph param b (i.val+11) (zc z)

theorem local_background (i : Fin 31) :
    Date.Local.Background (kapF i.succ) (env h i) (kapF i.succ : ℝ)
      (1+Forest.bb param (i.val+11)) (density h i) := by
  have hk : 0 ≤ (kapF i.succ : ℝ) := by unfold kapF; positivity
  exact ⟨hk,le_rfl,fun z => (orphan_envelope h i (zc z)).1,
    fun z => (orphan_envelope h i (zc z)).2⟩

#print axioms orphan_envelope
#print axioms local_background
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
