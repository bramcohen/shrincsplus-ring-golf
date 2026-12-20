import Uniform2754HighSourceOrderedEventOrdWordIndex

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000
local notation "Z" => Forest.Off

variable (w : ℕ → Bool) {u : Data} {p : Forest.FPar} (hrate : Rates u p) (ok : Valid u)
local notation "S" => Forest.SS p w
local notation "K" => Forest.KK p w

theorem premiums (p : Forest.FPar) (t : ℕ) : 0 ≤ Forest.aa p t ∧ 0 ≤ Forest.bb p t := by
  unfold Forest.aa Forest.bb
  split_ifs <;> constructor <;> first | exact le_rfl | exact le_max_right _ _

theorem SS_step {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 45) (x : Z) :
    S t x = if x.val = root (w (t-1)) then (1+Forest.aa p t) * K t x
    else if side (w (t-1)) x.val then (1+Forest.bb p t) * K t x else K t x - 1 := by
  unfold Forest.KK Forest.SS
  rw [show 46-t = 46-(t+1)+1 by omega,Forest.SSk,show 45-(46-(t+1)) = t by omega,if_pos ht]
  simp only [← root_iff,side_iff]

include hrate in
theorem SS_nonneg {t : ℕ} (hl : 1 ≤ t) (hu : t ≤ 46) (x : Z) : 0 ≤ S t x := by
  induction hu using Nat.decreasingInduction generalizing x with
  | self => simp [Forest.SS,Forest.SSk]
  | of_succ t ht ih =>
    have hk : 1 ≤ K t x := by
      unfold Forest.KK Forest.Kf
      have hf (y : Z) : 1 ≤ 1 + Forest.pp p t * S (t+1) y :=
        le_add_of_nonneg_right (mul_nonneg (hrate ht).1.1 (ih (by omega) y))
      exact one_le_mul_of_one_le_of_one_le (hf _) (hf _)
    rw [SS_step w (p:=p) hl (by omega)]
    split_ifs
    · exact mul_nonneg (add_nonneg zero_le_one (premiums p t).1) (zero_le_one.trans hk)
    · exact mul_nonneg (add_nonneg zero_le_one (premiums p t).2) (zero_le_one.trans hk)
    · exact sub_nonneg.mpr hk

include hrate in
theorem K_le {t : ℕ} (ht : 8 ≤ t) (hu : t ≤ 45)
    (ih : ∀ y, S (t+1) y ≤ scaled (u.pot (t+1) (w t) (w (t+1)) y.val)) (x : Z) :
    K t x ≤ (u.K t (w t) (w (t+1)) x.val : ℝ) / (D:ℝ)^4 := by
  have hp := (hrate (t:=t) (by omega)).1
  have h0 (j : ℕ) : 0 ≤ 1 + Forest.pp p t * S (t+1) (Forest.kidsd w x t j) :=
    add_nonneg zero_le_one (mul_nonneg hp.1 (SS_nonneg w hrate (by omega) (by omega) _))
  have hle (j : ℕ) : 1 + Forest.pp p t * S (t+1) (Forest.kidsd w x t j) ≤
      1 + scaled (u.pp t) * scaled (u.pot (t+1) (w t) (w (t+1)) (child (w t) x.val j)) := by
    rw [← child_val]
    exact add_le_add_right (mul_le_mul hp.2.2 (ih _) (SS_nonneg w hrate (by omega) (by omega) _)
      (sc0 _)) _
  refine (mul_le_mul (hle 0) (hle 1) (h0 1) ((h0 0).trans (hle 0))).trans ?_
  unfold Data.K scaled
  push_cast
  have hd := dpos
  apply le_of_eq
  field_simp

private theorem paid {w k s : ℕ} (hc : w*k ≤ s*D^4) :
    scaled w * ((k : ℝ) / (D:ℝ)^4) ≤ scaled s := by
  have hd := dpos
  unfold scaled
  field_simp
  rw [mul_comm _ (s:ℝ)]
  exact_mod_cast hc

private theorem normal {k s : ℕ} (hc : k ≤ (s+D)*D^3) :
    (k : ℝ) / (D:ℝ)^4 ≤ scaled s + 1 := by
  have hd := dpos
  unfold scaled
  field_simp
  have hc' : (k : ℝ) ≤ ((s : ℝ)+D)*D^3 := by exact_mod_cast hc
  linarith

include hrate ok in
theorem SS_le {t : ℕ} (ht : 8 ≤ t) (hu : t ≤ 46) (x : Z) :
    S t x ≤ scaled (u.pot t (w (t-1)) (w t) x.val) := by
  induction hu using Nat.decreasingInduction generalizing x with
  | self => simpa [Forest.SS,Forest.SSk] using sc0 (u.pot 46 (w 45) (w 46) x.val)
  | of_succ t h46 ih =>
    have hk := K_le w hrate ht (by omega) (ih (by omega)) x
    have hr := (hrate h46).2 ht
    have hc := ok.back ht (by omega) (w (t-1)) (w t) (w (t+1)) (ZMod.val_lt x)
    rw [SS_step w (p:=p) (by omega) (by omega)]
    simp only [Data.back,beq_iff_eq] at hc
    split
    · rename_i he
      have hw : 1+Forest.aa p t ≤ scaled (u.hit t) := hr.1
      apply le_trans (mul_le_mul_of_nonneg_left hk (add_nonneg zero_le_one (premiums p t).1))
      apply le_trans (mul_le_mul_of_nonneg_right hw (by positivity))
      apply paid
      simpa [he] using hc
    · rename_i he
      split
      · rename_i hs
        have hw : 1+Forest.bb p t ≤ scaled (u.partner t) := hr.2
        apply le_trans (mul_le_mul_of_nonneg_left hk (add_nonneg zero_le_one (premiums p t).2))
        apply le_trans (mul_le_mul_of_nonneg_right hw (by positivity))
        apply paid
        simpa [he,hs] using hc
      · rename_i hs
        have hn : u.K t (w t) (w (t+1)) x.val ≤ (u.pot t (w (t-1)) (w t) x.val + D)*D^3 := by simpa [he,hs] using hc
        rw [sub_le_iff_le_add]
        apply hk.trans
        exact normal hn


#print axioms SS_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
