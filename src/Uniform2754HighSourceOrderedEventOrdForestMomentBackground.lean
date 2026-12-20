import Uniform2754HighSourceOrderedEventOrdForestMomentNat
import Uniform2754HighSourceOrderedEventOrdForestMomentGrid
import Uniform2754HighSourceOrderedEventOrdForestAbsolute
import Uniform2754HighSourceOrderedEventOrdForestTailFlow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

def momRow (i : Fin 15) : ForestMoment.Input := ⟨i,false,0⟩

theorem carry_bounds (i : Fin 15) (x : Z) :
    let t := i.val+31
    0 ≤ Forest.orph param b t x ∧ Forest.orph param b t x ≤
      ((rows h).num t x.val : ℝ) / (rows h).den t x.val * scaled ((rows h).carry t x.val) := by
  dsimp only
  unfold Rows.carry
  split
  · exact orphan_bounds h (by omega) (by omega) x
  · have hx := late_orphan_bounds h (i.val+31-42) (by omega) x
    rw [show i.val+31-42+42 = i.val+31 by omega] at hx
    exact hx

private theorem mom_num {u m v k d c : ℕ} (hd : 0 < (d:ℝ))
    (hc : u*m*v*k*100000 ≤ c*d*D^2) :
    (u:ℝ)/d * scaled m * scaled v * ((k:ℝ)/10) ≤ (c:ℝ)/1000000 := by
  have hD := dpos
  have hh : (u:ℝ)*m*v*k*100000 ≤ (c:ℝ)*d*D^2 := by exact_mod_cast hc
  unfold scaled
  field_simp
  linarith

theorem mom_v : ∀ i : Fin 15, 0 ≤ (momRow i).v ∧
    (momRow i).v ≤ ((↑(if i.val+31 == 45 then 19 else 30 : ℕ)) : ℚ)/10 := by
  decide +kernel

theorem mom_orphan (i : Fin 15) (x : Z) :
    let t := i.val+31
    0 ≤ Forest.orph param b t x * (1+Forest.bb param t) * ((momRow i).v : ℝ) ∧
    Forest.orph param b t x * (1+Forest.bb param t) * ((momRow i).v : ℝ) ≤
      ((rows h).momLimit t x.val : ℝ)/1000000 := by
  let t := i.val+31
  let k := if t == 45 then 19 else 30
  have ho := carry_bounds h i x
  have hc := allBelow_spec (Eq.mp (Bool.and_eq_true _ _) (moment_bounds h i)).1 x.val (ZMod.val_lt x)
  rw [Rows.checkMom,decide_eq_true_eq,bb_r] at hc
  have hk : ((momRow i).v : ℝ) ≤ (k:ℝ)/10 := by
    have hw : (momRow i).v ≤ (k:ℚ)/10 := (mom_v i).2
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hw
  have hv := ((rates (t:=t) (by unfold t; omega)).2 (by unfold t; omega)).2
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums t).2
  have hp : (0:ℝ) ≤ (momRow i).v := by exact_mod_cast (mom_v i).1
  have hle := mul_le_mul ho.2 hv hb (ho.1.trans ho.2)
  have hz := mul_nonneg ho.1 hb
  exact ⟨mul_nonneg hz hp,(mul_le_mul hle hk hp (hz.trans hle)).trans
    (mom_num (den_pos h t x.val) hc)⟩

variable (path : ℕ → Site) (hp : ∀ s, path (s+1) = step (path s) ((rows h).bits s))
include hp in
theorem mom_limit_eq (i : Fin 15) (z : Site) :
    let t := i.val+31
    ((rows h).momLimit t (off path t z).val : ℝ)/1000000 =
      (ForestMoment.envelope (2*cc (rt path b (t-2))-2) (cc (rt path b (t-1))) (cc z) : ℝ) := by
  let t := i.val+31
  have hroot : cc (rt path b (t-2)) = parentCC h t + (-2*zc (path (t-1))) -
      ((b (t-1)).toNat : Z) := by
    have he := off_rt path b hp (t:=t-1) (by unfold t; omega)
    unfold off at he
    unfold cc parentCC
    rw [← he,show t-1-1 = t-2 by omega]
    ring
  have hs := step_zc (path (t-1)) (b (t-1))
  rw [← hp (t-1),Nat.sub_add_cancel (by unfold t; omega)] at hs
  have eq : (2*cc (rt path b (t-2))-2+34-cc z).val =
      ((rows h).X t+34+2*(off path t z).val)%2049 := by
    rw [← ZMod.val_natCast (n:=2049)]
    push_cast
    rw [ZMod.natCast_zmod_val,X_eq,hroot]
    unfold cc off
    rw [hs]
    ring_nf
  dsimp only
  unfold ForestMoment.envelope Rows.momLimit
  dsimp only
  rw [eq]
  let n := ((rows h).X t+34+2*(off path t z).val)%2049+1
  have el : ForestCert.late n = ForestMoment.late n := by
    unfold ForestCert.late ForestMoment.late
    rfl
  unfold ForestMoment.Input.env ForestMoment.Input.bg
  simp only [Bool.true_and, Bool.false_and, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, if_false]

  rw [el]
  unfold n t
  generalize ((rows h).X (i.val+31)+34+2*(off path (i.val+31) z).val)%2049+1 = m
  split_ifs <;> push_cast <;> first | rfl | (exfalso; omega)

include hp in
theorem moment_background (i : Fin 15) :
    let t := i.val+31
    Date.Local.Background (momRow i).v
      (ForestMoment.envelope (2*cc (rt path b (t-2))-2) (cc (rt path b (t-1))))
      ((momRow i).v : ℝ) (1+(rowB param t:ℝ)) (absolute h path t) := by
  have hb (z : Site) := mom_orphan h i (off path (i.val+31) z)
  refine ⟨by exact_mod_cast (mom_v i).1,le_rfl,?_,?_⟩
  · intro z
    unfold absolute
    rw [background_eq param path b hp (by omega),rowB_eq param (by omega)]
    exact (hb z).1
  · intro z
    unfold absolute
    rw [background_eq param path b hp (by omega),rowB_eq param (by omega)]
    exact (hb z).2.trans_eq (mom_limit_eq h path hp i z)

#print axioms moment_background
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
