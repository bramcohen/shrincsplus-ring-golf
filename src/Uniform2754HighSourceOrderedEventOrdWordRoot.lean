import Uniform2754HighSourceOrderedEventOrdWordRootTicks
import Uniform2754HighSourceOrderedEventOrdForestEarlyCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

private theorem early_product_le {x y : ℝ} {u v : ℕ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ u/(D:ℝ)^4) (hy : y ≤ v/(D:ℝ)^4) :
    x*y ≤ (((u*v+D^4-1)/D^4 : ℕ) : ℝ)/(D:ℝ)^4 := by
  have hd := dpos
  have hc := le_ceil_div (u*v) (D^4) (by decide)
  have hr : (u:ℝ)*v ≤ (D:ℝ)^4 * (((u*v+D^4-1)/D^4 : ℕ) : ℝ) := by exact_mod_cast hc
  refine (mul_le_mul hx hy hy0 (hx0.trans hx)).trans ?_
  field_simp
  linarith

variable (w : ℕ → Bool) {u : Data} {p : Forest.FPar} (hrate : Rates u p) (ok : Valid u)
local notation "Z" => Forest.Off
local notation "S" => Forest.SS p w
local notation "K" => Forest.KK p w

include hrate ok in
private theorem earlyK_bound (n t : ℕ) (ht : 1 ≤ t) (hu : t+n ≤ 45) (hl : 7 ≤ t+n)
    (x : Z) (hc : safe n x.val = true) :
    K t x ≤ (earlyK u n t x.val : ℝ) / (D:ℝ)^4 := by
  induction n generalizing t x with
  | zero =>
    have hp := (hrate (t:=t) (by omega)).1
    have h0 (j : ℕ) : 0 ≤ 1 + Forest.pp p t * S (t+1) (Forest.kidsd w x t j) :=
      add_nonneg zero_le_one (mul_nonneg hp.1 (SS_nonneg w hrate (by omega) (by omega) _))
    have hle (j : ℕ) : 1 + Forest.pp p t * S (t+1) (Forest.kidsd w x t j) ≤
        1 + scaled (u.pp t) * scaled (u.pot (t+1) (w t) (w (t+1)) (child (w t) x.val j)) := by
      rw [← child_val]
      exact add_le_add_right (mul_le_mul hp.2.2 (SS_le w hrate ok (by omega) (by omega) _)
        (SS_nonneg w hrate (by omega) (by omega) _) (sc0 _)) _
    refine (mul_le_mul (hle 0) (hle 1) (h0 1) ((h0 0).trans (hle 0))).trans ?_
    rw [earlyK]
    refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((le_both (fun d => u.K t (w t) d x.val) (w (t+1))).trans
        (le_both (fun c => both fun d => u.K t c d x.val) (w t)))) (by positivity))
    unfold Data.K scaled
    push_cast
    have hd := dpos
    apply le_of_eq
    field_simp
  | succ n ih =>
    have hp := (hrate (t:=t) (by omega)).1
    have aux (j : ℕ) (hj : j = 0 ∨ j = 1) :
        let y := Forest.kidsd w x t j
        0 ≤ 1+Forest.pp p t*S (t+1) y ∧
        1+Forest.pp p t*S (t+1) y ≤ (earlyK u n (t+1) (child (w t) x.val j) : ℝ)/(D:ℝ)^4 := by
      intro y
      have hy : y.val = child (w t) x.val j := child_val w t x j
      have hh : (y.val ≠ root (w t) ∧ side (w t) y.val = false) ∧
          safe n y.val = true := by
        rw [hy]
        simp only [safe,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at hc
        rcases hj with rfl|rfl <;> cases w t
        · exact hc.1.1.1
        · exact hc.1.2
        · exact hc.1.1.2
        · exact hc.2
      have hs := SS_nonneg w hrate (by omega) (by omega : t+1 ≤ 46) y
      refine ⟨add_nonneg zero_le_one (mul_nonneg hp.1 hs),?_⟩
      rw [← hy]
      refine le_trans ?_ (ih (t+1) (by omega) (by omega) (by omega) y hh.2)
      refine (add_le_add_right (mul_le_of_le_one_left hs hp.2.1) 1).trans ?_
      rw [SS_step w (p:=p) (by omega) (by omega),Nat.add_sub_cancel,if_neg hh.1.1,hh.1.2]
      simp
    rw [earlyK]
    refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_both _ (w t))) (by positivity))
    exact early_product_le (aux 0 (.inl rfl)).1 (aux 1 (.inr rfl)).1
      (aux 0 (.inl rfl)).2 (aux 1 (.inr rfl)).2

theorem root_K (large wide z : Bool) {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 45) :
    Forest.KK (parameters large wide z) w t (Forest.eps w t) ≤ 2001/2000 := by
  obtain _|s := t
  · omega
  have hc := checked large (w s) ⟨s,by omega⟩
  unfold rootCheck at hc
  have v := earlyK_bound w (rates large wide z) (valid large) (7-(s+1)) (s+1) ht
    (by omega) (by omega) (Forest.eps w (s+1)) (by rw [root_val]; exact safe_roots ⟨s,by omega⟩ (w s))
  rw [root_val] at v
  apply v.trans
  have hd := dpos
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast hc

#print axioms root_K
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
