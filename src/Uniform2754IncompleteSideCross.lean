import Uniform2754IncompleteSideChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

def Cross (pn pd bn bd units value charge : ℕ) :=
  bn * (2048*pn + units*pd) * value ≤ bd * 2048 * pn * charge

theorem crossBound {pn pd bn bd units value charge : ℕ} {base p fee : ℚ}
    (np : 0 < pn) (dp : 0 < pd) (db : 0 < bd) (hp : p = (pn:ℚ)/pd)
    (hb : base = (bn:ℚ)/bd) (bound : fee * 2048 ≤ (units:ℚ))
    (ok : Cross pn pd bn bd units value charge) :
    base * (1 + fee / p) * value ≤ (charge:ℚ) := by
  have pos : 0 < p := by rw [hp]; positivity
  have nn : 0 ≤ base := by rw [hb]; positivity
  have lim : fee ≤ (units:ℚ)/2048 := (le_div_iff₀ (by norm_num : (0:ℚ) < 2048)).mpr bound
  have high : base * (1 + (units:ℚ)/2048 / p) * value =
      (bn * (2048*(pn:ℚ) + units*pd) * value) / (bd * 2048 * (pn:ℚ)) := by
    rw [hb,hp]
    field_simp
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right lim pos.le)) nn)
      (Nat.cast_nonneg value)) ?_
  rw [high,div_le_iff₀ (by positivity),mul_comm (charge:ℚ)]
  unfold Cross at ok
  exact_mod_cast ok

#print axioms crossBound
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
