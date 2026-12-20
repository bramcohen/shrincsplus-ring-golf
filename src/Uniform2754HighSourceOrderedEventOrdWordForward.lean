import Uniform2754HighSourceOrderedEventOrdWordIncoming
import Uniform2754HighSourceOrderedEventOrdWordSeed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
noncomputable section
local notation "Z" => Forest.Off
variable (w : ℕ → Bool) {p : Forest.FPar} {u : Data}

def MassBound (p : Forest.FPar) (u : Data) (s : ℕ) : Prop :=
  ∀ y : Z, 0 ≤ total w p s y ∧ total w p s y ≤ scaled (u.mass s (w (s-2)) (w (s-1)) (w s) y.val)

theorem scale_mono {x y : ℕ} (h : x ≤ y) : scaled x ≤ scaled y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) dpos.le

theorem incoming_bounds {s : ℕ} (hs : 7 ≤ s) (ih : MassBound w p u s) (x : Z) :
    0 ≤ arriving w p (s+1) x ∧
    arriving w p (s+1) x ≤ scaled (u.inc (s+1) (w (s-1)) (w s) x.val) := by
  have h0 := ih (Forest.par0 w (s+1) x)
  have h1 := ih (Forest.par1 w (s+1) x)
  refine ⟨add_nonneg h0.1 h1.1,?_⟩
  have hmax : u.parents (s+1) (w (s-2)) (w (s-1)) (w s) x.val ≤
      u.inc (s+1) (w (s-1)) (w s) x.val := by
    unfold Data.inc
    cases w (s-2)
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply le_trans _ (scale_mono hmax)
  simp only [Data.parents,Nat.add_sub_cancel,par0_val,par1_val] at h0 h1 ⊢
  split
  · rename_i hu
    split
    · rename_i he
      rw [zero_in w p (by omega) hu x he]
      exact sc0 _
    · rw [arriving,Nat.add_sub_cancel]
      by_cases hy : Reach w s (Forest.par0 w (s+1) x)
      · have hz : ¬ Reach w s (Forest.par1 w (s+1) x) := fun h => exclusive w hu x ⟨hy,h⟩
        rw [absent w p (by omega) hz,add_zero]
        exact h0.2.trans (scale_mono (le_max_left _ _))
      rw [absent w p (by omega) hy,zero_add]
      exact h1.2.trans (scale_mono (le_max_right _ _))
  · simpa only [arriving,Nat.add_sub_cancel,scaled,Nat.cast_add,add_div] using add_le_add h0.2 h1.2

private theorem div_mult {a m v d : ℕ} (hd : 0 < (d:ℝ)) (hc : a*m ≤ v*d) :
    (a:ℝ)/d * scaled m ≤ scaled v := by
  have hp := dpos
  unfold scaled
  field_simp
  first | exact_mod_cast hc | rw [mul_comm _ (v:ℝ)]; exact_mod_cast hc

variable (hrate : Rates u p) (ok : Valid u)
include hrate ok

theorem total_bounds {t : ℕ} (ht : 7 ≤ t) (hu : t ≤ 44) : MassBound w p u t := by
  induction t,ht using Nat.le_induction with
  | base => exact seed_bound w hrate ok
  | succ s hs ih =>
    intro x
    have he := e_bounds_through w hrate ok (t:=s+1) (by omega) (by omega) x
    rw [if_neg (show ¬ s+1 < 8 by omega),Nat.add_sub_cancel] at he
    have hv := incoming_bounds w hs (ih (by omega)) x
    have hc := ok.forward (by omega) hu (w (s-1)) (w s) (w (s+1)) (ZMod.val_lt x)
    rw [Data.forward,decide_eq_true_eq] at hc
    rw [total_formula w p (by omega),source_formula,show s+1-2 = s-1 by omega,Nat.add_sub_cancel]
    refine ⟨mul_nonneg he.1 (add_nonneg hv.1 (sc0 _)),?_⟩
    refine le_trans ?_ (div_mult (den_pos u _ _ _ _) hc)
    refine mul_le_mul he.2 ?_ (add_nonneg hv.1 (sc0 _)) (he.1.trans he.2)
    simpa only [scaled,Nat.cast_add,add_div] using
      add_le_add_left hv.2 (scaled (src (w (s-1)) (w s) x.val))

theorem orphan_bounds {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 45) (x : Z) :
    0 ≤ Forest.orph p w t x ∧ Forest.orph p w t x ≤
    (u.num t (w (t-1)) (w t) x.val : ℝ) / u.den t (w (t-1)) (w t) x.val *
      scaled (u.inc t (w (t-2)) (w (t-1)) x.val) := by
  obtain _|s := t
  · omega
  have he := e_bounds_through w hrate ok (by omega) hi x
  rw [if_neg (by omega : ¬ s+1 < 8)] at he
  have hv := incoming_bounds w (s:=s) (by omega) (total_bounds w hrate ok (by omega) (by omega)) x
  rw [orph_formula w p (by omega),show s+1-2 = s-1 by omega,Nat.add_sub_cancel]
  exact ⟨mul_nonneg he.1 hv.1,mul_le_mul he.2 hv.2 hv.1 (he.1.trans he.2)⟩

#print axioms orphan_bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
