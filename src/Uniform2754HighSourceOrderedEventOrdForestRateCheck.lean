import Uniform2754HighSourceOrderedEventOrdForestWitness
import Uniform2754HighSourceOrderedEventOrdForestRates
import Uniform2754HighSourceOrderedEventSpecialRows
import Uniform2754HighSourceOrderedEventOrdKapFloor
import Uniform2754HighSourceOrderedEventBulkBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

def param : Forest.FPar := ⟨16,29,true⟩
abbrev scaled (n : ℕ) : ℝ := (n : ℝ) / (D : ℝ)
theorem dpos : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by decide)

private theorem pos46 : 0 < ForestMass.weight param 46 := by decide +kernel
private theorem w0 (t : ℕ) : 0 ≤ ForestMass.weight param t :=
  mul_nonneg (Nat.cast_nonneg _) (rowR_nonneg _ _ _)
theorem rateOK : RatesOK param.q (rowR param.u param.z) (Frow (ForestMass.weight param)) :=
  ratesOK_row _ _ _ (fun _ => rfl) w0 pos46

private theorem numCheck :
    allBelow (fun t =>
      (specPP D 16 29 true t ≤ pRate t) &&
      (if 8 ≤ t then
        D ≤ aRate t && D ≤ bRate t &&
        D*D ≤ FlN D (rowWl D 16 29 true) t * aRate t &&
        D*D ≤ klN D (rowWl D 16 29 true) t * bRate t
       else true)) 46 = true := by decide +kernel

private theorem invAux {x : ℚ} {l u : ℕ} (hx : 0 < x) (hl : (l : ℚ) ≤ D * x)
    (hu : D ≤ u) (hc : D * D ≤ l * u) :
    1 + max (x⁻¹-1) 0 ≤ (u : ℚ) / D := by
  have hd : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by decide)
  have hc' : (D : ℚ) * D ≤ l * (u : ℚ) := by exact_mod_cast hc
  have h := hc'.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg u))
  rw [mul_assoc] at h
  have he : x⁻¹ ≤ (u : ℚ) / D := by
    rw [inv_eq_one_div,div_le_div_iff₀ hx hd,one_mul,mul_comm (u : ℚ)]
    exact le_of_mul_le_mul_left h hd
  have ho : (1 : ℚ) ≤ u / (D : ℚ) := (one_le_div hd).mpr (by exact_mod_cast hu)
  rw [add_max]
  exact max_le (by linarith) (by linarith)

theorem rates {t : ℕ} (ht : t < 46) :
    (0 ≤ Forest.pp param t ∧ Forest.pp param t ≤ 1 ∧ Forest.pp param t ≤ scaled (pRate t)) ∧
    (8 ≤ t → 1 + Forest.aa param t ≤ scaled (aRate t) ∧
              1 + Forest.bb param t ≤ scaled (bRate t)) := by
  have hd : 0 < D := by decide
  have hwl : ∀ s, (rowWl D 16 29 true s : ℚ) ≤ D * ForestMass.weight param s :=
    fun s => rowWl_le true s (by decide : 0 < 16)
  have hwu : ∀ s, (D : ℚ) * ForestMass.weight param s ≤ rowWu D 16 29 true s :=
    fun s => rowWu_ge true s (by decide : 0 < 16)
  have h46 := Frow_46 (ForestMass.weight param)
  have hF := fun s (hs : s < 46) => Frow_rec (ForestMass.weight param) hs
  have hc := allBelow_spec numCheck t ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  constructor
  · rw [← pp_eq param (by omega)]
    have hl : 0 ≤ pp param.q (rowR param.u param.z) (Frow (ForestMass.weight param)) t :=
      ppq_nonneg rateOK t
    have hu := pp_le_one rateOK t
    have hm := pp_le_ppuN hd rateOK.hw rateOK.hF hwl hwu h46 hF ht
    have hm' : pp param.q (rowR param.u param.z) (Frow (ForestMass.weight param)) t ≤
        (pRate t : ℚ) / D :=
      hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc.1) (Nat.cast_nonneg _))
    unfold scaled
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu, by simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hm'⟩
  · intro h8
    rw [if_pos h8] at hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    have hl := (FlN_le hd rateOK.hw rateOK.hF hwl hwu h46 hF (t:=t) (by omega)).1
    have hk := klN_le (N:=D) (wl:=rowWl D 16 29 true) (wu:=rowWu D 16 29 true)
      hd rateOK.hw rateOK.hF hwl hwu h46 hF (s:=t) (by omega)
    have ha := invAux (Frow_pos _ w0 pos46 t) hl hc.2.1.1.1 hc.2.1.2
    have hb := invAux (add_pos_of_nonneg_of_pos (w0 t) (Frow_pos _ w0 pos46 (t+1)))
      hk hc.2.1.1.2 hc.2.2
    rw [← rowA_eq param (by omega),← rowB_eq param (by omega)]
    unfold scaled rowA rowB
    exact ⟨by simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr ha, by simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hb⟩

#print axioms rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
