import Uniform2754HighSourceOrderedEventOrdWordIndex
import Uniform2754HighSourceOrderedEventOrdWordWitness

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 8000000

def parameters (large wide z : Bool) : Forest.FPar :=
  ⟨if wide then 64 else 16, if large then 29 else 1, z⟩

def rateCheck (u : Data) (p : Forest.FPar) :=
    allBelow (fun t =>
      (specPP D p.u p.q p.z t ≤ u.pp t) &&
      (if 8 ≤ t then
        D ≤ u.hit t && D ≤ u.partner t &&
        D*D ≤ FlN D (rowWl D p.u p.q p.z) t * u.hit t &&
        D*D ≤ klN D (rowWl D p.u p.q p.z) t * u.partner t
       else true)) 46

theorem rateChecks (large wide z : Bool) :
    rateCheck (data large) (parameters large wide z) = true := by
  cases large <;> cases wide <;> cases z <;> decide +kernel

theorem positive (large wide z : Bool) :
    0 < ForestMass.weight (parameters large wide z) 46 := by
  cases large <;> cases wide <;> cases z <;> decide +kernel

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

theorem rates_of_check (u : Data) (p : Forest.FPar) (hu : 0 < p.u)
    (pos46 : 0 < ForestMass.weight p 46) (numCheck : rateCheck u p = true) :
    Rates u p := by
  intro t ht
  have w0 (i : ℕ) : 0 ≤ ForestMass.weight p i :=
    mul_nonneg (Nat.cast_nonneg _) (rowR_nonneg _ _ _)
  have rateOK : RatesOK p.q (rowR p.u p.z) (Frow (ForestMass.weight p)) :=
    ratesOK_row _ _ _ (fun _ => rfl) w0 pos46
  unfold rateCheck at numCheck
  have hd : 0 < D := by decide
  have hwl : ∀ s, (rowWl D p.u p.q p.z s : ℚ) ≤ D * ForestMass.weight p s :=
    fun s => rowWl_le p.z s hu
  have hwu : ∀ s, (D : ℚ) * ForestMass.weight p s ≤ rowWu D p.u p.q p.z s :=
    fun s => rowWu_ge p.z s hu
  have h46 := Frow_46 (ForestMass.weight p)
  have hF := fun s (hs : s < 46) => Frow_rec (ForestMass.weight p) hs
  have hc := allBelow_spec numCheck t ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  constructor
  · rw [← pp_eq p (by omega)]
    have hl : 0 ≤ pp p.q (rowR p.u p.z) (Frow (ForestMass.weight p)) t :=
      ppq_nonneg rateOK t
    have hu := pp_le_one rateOK t
    have hm := pp_le_ppuN hd rateOK.hw rateOK.hF hwl hwu h46 hF ht
    have hm' : pp p.q (rowR p.u p.z) (Frow (ForestMass.weight p)) t ≤
        (u.pp t : ℚ) / D :=
      hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc.1) (Nat.cast_nonneg _))
    unfold scaled
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu, by simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hm'⟩
  · intro h8
    rw [if_pos h8] at hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    have hl := (FlN_le hd rateOK.hw rateOK.hF hwl hwu h46 hF (t:=t) (by omega)).1
    have hk := klN_le (N:=D) (wl:=rowWl D p.u p.q p.z) (wu:=rowWu D p.u p.q p.z)
      hd rateOK.hw rateOK.hF hwl hwu h46 hF (s:=t) (by omega)
    have ha := invAux (Frow_pos _ w0 pos46 t) hl hc.2.1.1.1 hc.2.1.2
    have hb := invAux (add_pos_of_nonneg_of_pos (w0 t) (Frow_pos _ w0 pos46 (t+1)))
      hk hc.2.1.1.2 hc.2.2
    rw [← rowA_eq p (by omega),← rowB_eq p (by omega)]
    unfold scaled rowA rowB
    exact ⟨by simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr ha, by simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hb⟩

theorem rates (large wide z : Bool) :
    Rates (data large) (parameters large wide z) := by
  intro t ht
  exact rates_of_check _ _ (by cases wide <;> simp [parameters])
    (positive large wide z) (rateChecks large wide z) ht

#print axioms rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
