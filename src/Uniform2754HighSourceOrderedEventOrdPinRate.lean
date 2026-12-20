import Uniform2754HighSourceOrderedEventOrdPinDirect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (h : Bool) (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

open ForestMoment (extend)

theorem run_rate {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) :
    (slack:ℝ)^2 ≤ (extend (ForestMoment.base h path)).d.w t * (1+(B t:ℝ)) ∧
      1 ≤ (extend (ForestMoment.base h path)).factor t := by
  have hr : (extend (ForestMoment.base h path)).d.w t = (stepRate t : ℝ) := by
    simp only [ForestMoment.extend,ForestMoment.auxSchedule,ForestMoment.splice,
      ForestMoment.base,stepRate,ForestMoment.rate]
    split <;> push_cast <;> rfl
  have hf : (extend (ForestMoment.base h path)).factor t = (stepFactor t : ℝ) := by
    simp only [ForestMoment.extend,ForestMoment.splice,stepFactor,ForestMoment.alpha]
    split <;> push_cast <;> rfl
  rw [hr,hf]
  have ht : 1 ≤ stepFactor t ∧ slack^2 * invCap t ≤ stepRate t := by
    obtain ⟨i,rfl⟩ : ∃ i : Fin 36, t = i.val+10 := ⟨⟨t-10,by omega⟩,by simp; omega⟩
    exact run_ticks i
  refine ⟨?_,by exact_mod_cast ht.1⟩
  suffices slack^2 ≤ stepRate t * (1+B t) by exact_mod_cast this
  let v := ForestMass.weight param t + F (t+1)
  have hp46 : 0 < ForestMass.weight param 46 := by decide +kernel
  have hw0 : ∀ s, 0 ≤ ForestMass.weight param s := fun _ => mul_nonneg (Nat.cast_nonneg _) (rowR_nonneg _ _ _)
  have hv : 0 < v := add_pos_of_nonneg_of_pos (hw0 t) (Frow_pos _ hw0 hp46 (t+1))
  have hd : 0 < D := by decide
  have hwl : ∀ s, (rowWl D 16 29 true s : ℚ) ≤ D * ForestMass.weight param s :=
    fun s => rowWl_le true s (by decide : 0 < 16)
  have hwu : ∀ s, (D : ℚ) * ForestMass.weight param s ≤ rowWu D 16 29 true s :=
    fun s => rowWu_ge true s (by decide : 0 < 16)
  have hF := (FlN_le hd rateOK.hw rateOK.hF hwl hwu (Frow_46 _)
    (fun s h' => Frow_rec _ h') (t:=t+1) (by omega)).2
  have hm : v ≤ invCap t := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℚ) < D)).mpr
    rw [Nat.cast_add,mul_comm]
    unfold v
    rw [mul_add]
    exact add_le_add (hwu t) hF
  have hs := (mul_le_mul_of_nonneg_left hm (sq_nonneg slack)).trans ht.2
  have hn := (mul_nonneg (sq_nonneg slack) hv.le).trans hs
  have he : v⁻¹ ≤ 1+B t := by
    change v⁻¹ ≤ 1+max (v⁻¹-1) 0
    linarith [le_max_left (v⁻¹-1) (0:ℚ)]
  exact (le_mul_inv_iff₀ hv |>.mpr hs).trans (mul_le_mul_of_nonneg_left he hn)

include hp in
theorem direct_rate {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) (z : Site)
    (hz : z ∈ kids (R (t-1))) :
    rawSolo R e (t,z) * (1+(B t:ℝ)) ≤ (slack:ℝ) * (extend (ForestMoment.base h path)).factor t := by
  have hc := rawSolo_cap h path hp lo hi z
  have hb := (rates (t:=t) (by omega)).2 (by omega) |>.2
  rw [← rowB_eq param (by omega)] at hb
  have hn : (0:ℝ) ≤ 1+B t := add_nonneg zero_le_one (by exact_mod_cast
    (show (0:ℚ) ≤ B t from le_max_right _ _))
  refine (mul_le_mul hc.2 hb hn (hc.1.trans hc.2)).trans ?_
  have hf : (extend (ForestMoment.base h path)).factor t = (stepFactor t : ℝ) := by
    simp only [ForestMoment.extend,ForestMoment.splice,stepFactor,ForestMoment.alpha]
    split <;> push_cast <;> rfl
  rw [hf,rawCap,if_pos hz,mul_one]
  obtain ⟨x,hx,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos (by omega),mem_singleton] at hx
  subst x
  have ho := off_step path b hp (t-1) (rt path b (t-1-1)) j
  rw [off_rt path b hp (by omega),Nat.sub_add_cancel (by omega)] at ho
  rw [ho,child_val,root_val]
  have hu : (rows h).direct t j.toNat ≤ slack * stepFactor t := by
    obtain ⟨i,rfl⟩ : ∃ i : Fin 36, t = i.val+10 := ⟨⟨t-10,by omega⟩,by simp; omega⟩
    exact direct_ticks h i ⟨j.toNat,by cases j <;> decide⟩
  simpa only [Rows.direct,scaled,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using
    (Rat.cast_le (K:=ℝ)).mpr hu

#print axioms run_rate
#print axioms direct_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
