import Uniform2754HighSourceOrderedEventOrdWordBackground
import Uniform2754HighSourceOrderedEventOrdForestAbsolute
import Uniform2754HighSourceOrderedEventOrdForestMomentBackground

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (w : ℕ → Bool) (p : Forest.FPar)
local notation "Z" => Forest.Off

variable (path : ℕ → Site) (hp : ∀ s, path (s+1) = step (path s) (w s))
variable {u : Data} (hrate : Rates u p) (ok : Valid u)
  (hkRate : ∀ t, u.kap t = price t) (orient : w 9 = true)

def absolute (t : ℕ) :=
  background p.q (rowR p.u p.z) (Frow (ForestMass.weight p))
    (fullRoots path w) (rowA p) (rowB p) 46 t

include hp hrate ok hkRate orient in
theorem absolute_bound (i : Fin 31) (z : Site) :
    0 ≤ absolute w p path (i.val+11) z *
      (1+(rowB p (i.val+11) : ℝ)) * (kapF i.succ : ℝ) ∧
    absolute w p path (i.val+11) z *
      (1+(rowB p (i.val+11) : ℝ)) * (kapF i.succ : ℝ) ≤
        (env w i (cc z - cc (path (i.val+11))) : ℝ) := by
  unfold absolute
  rw [background_eq p path w hp (by omega),rowB_eq p (by omega)]
  simpa only [off,cc,mul_sub] using orphan_envelope w hrate ok hkRate orient i (off path (i.val+11) z)

include hp hrate ok hkRate orient in
theorem absolute_background (i : Fin 31) :
    Date.Local.Background (kapF i.succ)
      (fun c => env w i (c - cc (path (i.val+11))))
      (kapF i.succ : ℝ) (1+(rowB p (i.val+11) : ℝ)) (absolute w p path (i.val+11)) :=
  ⟨by unfold kapF; positivity, le_rfl,
    fun z => (absolute_bound w p path hp hrate ok hkRate orient i z).1, fun z => (absolute_bound w p path hp hrate ok hkRate orient i z).2⟩

theorem root_pair (i : Fin 31) :
    (kids (fullRoots path w (i.val+10))).image cc ⊆
      Date.pair (2*cc (rt path w (i.val+9))-2) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨y,hy,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos (by omega),Finset.mem_singleton] at hy
  rw [hy,cc_step]
  simp only [Date.pair,Finset.mem_insert,Finset.mem_singleton]
  cases j
  · right
    simp
  · left
    simp

private theorem mom_num {u m v k d c : ℕ} (hd : 0 < (d:ℝ))
    (hc : u*m*v*k*100000 ≤ c*d*D^2) :
    (u:ℝ)/d * scaled m * scaled v * ((k:ℝ)/10) ≤ (c:ℝ)/1000000 := by
  have hD := dpos
  have hh : (u:ℝ)*m*v*k*100000 ≤ (c:ℝ)*d*D^2 := by exact_mod_cast hc
  unfold scaled
  field_simp
  linarith

include hrate ok in
theorem mom_orphan (i : Fin 15) (x : Z) :
    let t := i.val+31
    0 ≤ Forest.orph p w t x * (1+Forest.bb p t) * ((momRow i).v : ℝ) ∧
    Forest.orph p w t x * (1+Forest.bb p t) * ((momRow i).v : ℝ) ≤
      (momCap (w (t-2)) (w (t-1)) x.val : ℝ)/1000000 := by
  let t := i.val+31
  let k := if t == 45 then 19 else 30
  have ho := orphan_bounds w hrate ok (t:=t) (by unfold t; omega) (by unfold t; omega) x
  have hc := ok.moment (t:=t) (by unfold t; omega) (by unfold t; omega) (w (t-2)) (w (t-1)) (w t) (ZMod.val_lt x)
  rw [Data.moment,decide_eq_true_eq] at hc
  have hk : ((momRow i).v : ℝ) ≤ (k:ℝ)/10 := by
    have hw : (momRow i).v ≤ (k:ℚ)/10 := (mom_v i).2
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hw
  have hv := ((hrate (t:=t) (by unfold t; omega)).2 (by unfold t; omega)).2
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums p t).2
  have hp : (0:ℝ) ≤ (momRow i).v := by exact_mod_cast (mom_v i).1
  have hle := mul_le_mul ho.2 hv hb (ho.1.trans ho.2)
  have hz := mul_nonneg ho.1 hb
  exact ⟨mul_nonneg hz hp,(mul_le_mul hle hk hp (hz.trans hle)).trans
    (mom_num (den_pos u t _ _ x.val) hc)⟩

include hp in
theorem mom_limit_eq (i : Fin 15) (z : Site) :
    let t := i.val+31
    (momCap (w (t-2)) (w (t-1)) (off path t z).val : ℝ)/1000000 =
      (ForestMoment.envelope (2*cc (rt path w (t-2))-2) (cc (rt path w (t-1))) (cc z) : ℝ) := by
  let t := i.val+31
  have hroot : cc (rt path w (t-2)) = parentCC w t + (-2*zc (path (t-1))) -
      ((w (t-1)).toNat : Z) := by
    have he := off_rt path w hp (t:=t-1) (by unfold t; omega)
    unfold off at he
    unfold cc parentCC
    rw [← he,show t-1-1 = t-2 by omega]
    ring
  have hs := step_zc (path (t-1)) (w (t-1))
  rw [← hp (t-1),Nat.sub_add_cancel (by unfold t; omega)] at hs
  have eq : (2*cc (rt path w (t-2))-2+34-cc z).val =
      (X (w (t-2)) (w (t-1))+34+2*(off path t z).val)%2049 := by
    rw [← ZMod.val_natCast (n:=2049)]
    push_cast
    rw [ZMod.natCast_zmod_val,X_eq,hroot]
    unfold cc off
    rw [hs]
    ring_nf
  dsimp only
  unfold ForestMoment.envelope momCap
  dsimp only
  rw [eq]
  let n := (X (w (t-2)) (w (t-1))+34+2*(off path t z).val)%2049+1
  have el : ForestCert.late n = ForestMoment.late n := by
    unfold ForestCert.late ForestMoment.late
    rfl
  unfold ForestMoment.Input.env ForestMoment.Input.bg
  simp only [Bool.true_and, Bool.false_and, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, if_false]

  rw [el]
  unfold n t
  generalize (X (w (i.val+31-2)) (w (i.val+31-1))+34+2*(off path (i.val+31) z).val)%2049+1 = m
  split_ifs <;> push_cast <;> first | rfl | (exfalso; omega)

include hp hrate ok in
theorem moment_background (i : Fin 15) :
    let t := i.val+31
    Date.Local.Background (momRow i).v
      (ForestMoment.envelope (2*cc (rt path w (t-2))-2) (cc (rt path w (t-1))))
      ((momRow i).v : ℝ) (1+(rowB p t:ℝ)) (absolute w p path t) := by
  have hb (z : Site) := mom_orphan w p hrate ok i (off path (i.val+31) z)
  refine ⟨by exact_mod_cast (mom_v i).1,le_rfl,?_,?_⟩
  · intro z
    unfold absolute
    rw [background_eq p path w hp (by omega),rowB_eq p (by omega)]
    exact (hb z).1
  · intro z
    unfold absolute
    rw [background_eq p path w hp (by omega),rowB_eq p (by omega)]
    exact (hb z).2.trans_eq (mom_limit_eq w path hp i z)

#print axioms moment_background
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
