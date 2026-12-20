import Uniform2754HighSourceOrderedEventOrdForestIndex
import Mathlib.Tactic.FieldSimp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

local notation "S" => Forest.SS param b
local notation "K" => Forest.KK param b

theorem sc0 (n : ℕ) : 0 ≤ scaled n := div_nonneg (Nat.cast_nonneg _) dpos.le

theorem premiums (t : ℕ) : 0 ≤ Forest.aa param t ∧ 0 ≤ Forest.bb param t := by
  unfold Forest.aa Forest.bb
  split_ifs <;> constructor <;> first | exact le_rfl | exact le_max_right _ _

theorem SS_step {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 45) (x : Z) :
    S t x = if x.val = (rows h).root t then (1+Forest.aa param t) * K t x
    else if (rows h).side t x.val then (1+Forest.bb param t) * K t x else K t x - 1 := by
  unfold Forest.KK Forest.SS
  rw [show 46-t = 46-(t+1)+1 by omega,Forest.SSk,show 45-(46-(t+1)) = t by omega,if_pos ht]
  simp only [← root_iff,side_iff]

theorem SS_nonneg {t : ℕ} (hl : 1 ≤ t) (hu : t ≤ 46) (x : Z) : 0 ≤ S t x := by
  induction hu using Nat.decreasingInduction generalizing x with
  | self => simp [Forest.SS,Forest.SSk]
  | of_succ t ht ih =>
    have hk : 1 ≤ K t x := by
      unfold Forest.KK Forest.Kf
      have hf (y : Z) : 1 ≤ 1 + Forest.pp param t * S (t+1) y :=
        le_add_of_nonneg_right (mul_nonneg (rates ht).1.1 (ih (by omega) y))
      exact one_le_mul_of_one_le_of_one_le (hf _) (hf _)
    rw [SS_step h hl (by omega)]
    split_ifs
    · exact mul_nonneg (add_nonneg zero_le_one (premiums t).1) (zero_le_one.trans hk)
    · exact mul_nonneg (add_nonneg zero_le_one (premiums t).2) (zero_le_one.trans hk)
    · exact sub_nonneg.mpr hk

theorem K_le {t : ℕ} (ht : 8 ≤ t) (hu : t ≤ 45)
    (ih : ∀ y, S (t+1) y ≤ scaled ((rows h).S (t+1) y.val)) (x : Z) :
    K t x ≤ ((rows h).K t x.val : ℝ) / (D:ℝ)^4 := by
  have hp := (rates (t:=t) (by omega)).1
  have h0 (j : ℕ) : 0 ≤ 1 + Forest.pp param t * S (t+1) (Forest.kidsd b x t j) :=
    add_nonneg zero_le_one (mul_nonneg hp.1 (SS_nonneg h (by omega) (by omega) _))
  have hle (j : ℕ) : 1 + Forest.pp param t * S (t+1) (Forest.kidsd b x t j) ≤
      1 + scaled ((rows h).pp t) * scaled ((rows h).S (t+1) ((rows h).child t x.val j)) := by
    rw [pp_r, ← child_val]
    exact add_le_add_right (mul_le_mul hp.2.2 (ih _) (SS_nonneg h (by omega) (by omega) _)
      (sc0 _)) _
  refine (mul_le_mul (hle 0) (hle 1) (h0 1) ((h0 0).trans (hle 0))).trans ?_
  unfold Rows.K scaled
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

theorem SS_le {t : ℕ} (ht : 8 ≤ t) (hu : t ≤ 46) (x : Z) :
    S t x ≤ scaled ((rows h).S t x.val) := by
  induction hu using Nat.decreasingInduction generalizing x with
  | self => simpa [Forest.SS,Forest.SSk] using sc0 ((rows h).S 46 x.val)
  | of_succ t h46 ih =>
    have hk := K_le h ht (by omega) (ih (by omega)) x
    have hr := (rates h46).2 ht
    have hc := (check_at h (by omega) (by omega : t ≤ 45) x).1 ht
    rw [SS_step h (by omega) (by omega)]
    simp only [Rows.back,beq_iff_eq] at hc
    split
    · rename_i he
      have hw : 1+Forest.aa param t ≤ scaled ((rows h).hit t) := by rw [aa_r]; exact hr.1
      apply le_trans (mul_le_mul_of_nonneg_left hk (add_nonneg zero_le_one (premiums t).1))
      apply le_trans (mul_le_mul_of_nonneg_right hw (by positivity))
      apply paid
      simpa [he] using hc
    · rename_i he
      split
      · rename_i hs
        have hw : 1+Forest.bb param t ≤ scaled ((rows h).partner t) := by rw [bb_r]; exact hr.2
        apply le_trans (mul_le_mul_of_nonneg_left hk (add_nonneg zero_le_one (premiums t).2))
        apply le_trans (mul_le_mul_of_nonneg_right hw (by positivity))
        apply paid
        simpa [he,hs] using hc
      · rename_i hs
        have hn : (rows h).K t x.val ≤ ((rows h).S t x.val + D)*D^3 := by simpa [he,hs] using hc
        rw [sub_le_iff_le_add]
        apply hk.trans
        exact normal hn

#print axioms SS_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
