import Uniform2754HighSourceOrderedEventOrdWordTicks
import Uniform2754HighSourceOrderedEventOrdPinRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) (w t))
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S
local notation "chainD" => ForestMoment.extend (schedule large wide z w path)
local notation "feeB" => (fun t => 1+(B t:ℝ))

open ForestMoment (extend)

theorem run_rate {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) :
    ((margin large t):ℝ)^2 ≤ (extend (schedule large wide z w path)).d.w t * (1+(B t:ℝ)) ∧
      1 ≤ (extend (schedule large wide z w path)).factor t := by
  have hr : (extend (schedule large wide z w path)).d.w t = (stepRate t : ℝ) := by
    simp only [ForestMoment.extend,ForestMoment.auxSchedule,ForestMoment.splice,
      schedule,base,stepRate,ForestMoment.rate]
    split <;> push_cast <;> rfl
  have hf : (extend (schedule large wide z w path)).factor t = (stepFactor t : ℝ) := by
    simp only [ForestMoment.extend,ForestMoment.splice,stepFactor,ForestMoment.alpha]
    split <;> push_cast <;> rfl
  rw [hr,hf]
  have ht : 1 ≤ stepFactor t ∧ (margin large t)^2 * upper P t ≤ stepRate t := by
    obtain ⟨i,rfl⟩ : ∃ i : Fin 36, t = i.val+10 := ⟨⟨t-10,by omega⟩,by simp; omega⟩
    exact ⟨(ForestCert.run_ticks i).1,run_ticks large wide z i⟩
  refine ⟨?_,by exact_mod_cast ht.1⟩
  suffices (margin large t)^2 ≤ stepRate t * (1+B t) by exact_mod_cast this
  let v := ForestMass.weight P t + F (t+1)
  have hp46 : 0 < ForestMass.weight P 46 := positive large wide z
  have hw0 : ∀ s, 0 ≤ ForestMass.weight P s := fun _ => mul_nonneg (Nat.cast_nonneg _) (rowR_nonneg _ _ _)
  have hv : 0 < v := add_pos_of_nonneg_of_pos (hw0 t) (Frow_pos _ hw0 hp46 (t+1))
  have hd : 0 < D := by decide
  have hwl : ∀ s, (rowWl D (Forest.FPar.u P) (Forest.FPar.q P) z s : ℚ) ≤ D * ForestMass.weight P s :=
    fun s => rowWl_le z s (by cases wide <;> simp [parameters])
  have hwu : ∀ s, (D : ℚ) * ForestMass.weight P s ≤ rowWu D (Forest.FPar.u P) (Forest.FPar.q P) z s :=
    fun s => rowWu_ge z s (by cases wide <;> simp [parameters])
  have hF := (FlN_le hd (rateOK large wide z).hw (rateOK large wide z).hF hwl hwu (Frow_46 _)
    (fun s h' => Frow_rec _ h') (t:=t+1) (by omega)).2
  have hm : v ≤ upper P t := by
    unfold upper
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℚ) < D)).mpr
    rw [Nat.cast_add,mul_comm]
    unfold v
    rw [mul_add]
    exact add_le_add (hwu t) hF
  have hs := (mul_le_mul_of_nonneg_left hm (sq_nonneg (margin large t))).trans ht.2
  have hn := (mul_nonneg (sq_nonneg (margin large t)) hv.le).trans hs
  have he : v⁻¹ ≤ 1+B t := by
    change v⁻¹ ≤ 1+max (v⁻¹-1) 0
    linarith [le_max_left (v⁻¹-1) (0:ℚ)]
  exact (le_mul_inv_iff₀ hv |>.mpr hs).trans (mul_le_mul_of_nonneg_left he hn)

theorem raw_nn (t : ℕ) (x : Site) : 0 ≤ rawSolo R e (t,x) := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  have he : ∀ s y, 0 ≤ e s y := bearing_nonneg (rateOK large wide z) hB
    (table_nonneg (rateOK large wide z) (roots:=R) hA hB 46)
  unfold rawSolo
  split
  · exact he _ _
  · exact orph_nonneg he _ _

include hp in
theorem direct_cap {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) (x : Site) (hx : x ∈ kids (R (t-1))) :
    0 ≤ rawSolo R e (t,x) ∧ rawSolo R e (t,x) ≤
    ((data large).num t (w (t-1)) (w t) (off path t x).val : ℝ) /
      (data large).den t (w (t-1)) (w t) (off path t x).val := by
  obtain _|s := t
  · omega
  rw [Nat.add_sub_cancel] at hx
  simp only [rawSolo,Nat.add_sub_cancel,if_pos hx,bearing_eq P path w hp hi]
  have h := e_bounds_through w (rates large wide z) (valid large) (by omega) hi (off path (s+1) x)
  rw [if_neg (by omega)] at h
  exact h

include hp in
theorem direct_rate {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) (x : Site)
    (hz : x ∈ kids (R (t-1))) :
    rawSolo R e (t,x) * (1+(B t:ℝ)) ≤ ((margin large t):ℝ) * (extend (schedule large wide z w path)).factor t := by
  have hc := direct_cap large wide z w path hp lo hi x hz
  have hb := (rates large wide z (t:=t) (by omega)).2 (by omega) |>.2
  rw [← rowB_eq P (by omega)] at hb
  have hn : (0:ℝ) ≤ 1+B t := add_nonneg zero_le_one (by exact_mod_cast
    (show (0:ℚ) ≤ B t from le_max_right _ _))
  refine (mul_le_mul hc.2 hb hn (hc.1.trans hc.2)).trans ?_
  have hf : (extend (schedule large wide z w path)).factor t = (stepFactor t : ℝ) := by
    simp only [ForestMoment.extend,ForestMoment.splice,stepFactor,ForestMoment.alpha]
    split <;> push_cast <;> rfl
  rw [hf]
  obtain ⟨x,hx,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos (by omega),mem_singleton] at hx
  subst x
  have ho := off_step path w hp (t-1) (rt path w (t-1-1)) j
  rw [off_rt path w hp (by omega),Nat.sub_add_cancel (by omega)] at ho
  rw [ho,WordDP.child_val,WordDP.root_val]
  have hu : direct (data large) t (w (t-1-1)) (w (t-1)) (w t) j.toNat ≤ (margin large t) * stepFactor t := by
    obtain ⟨i,rfl⟩ : ∃ i : Fin 36, t = i.val+10 := ⟨⟨t-10,by omega⟩,by simp; omega⟩
    exact direct_ticks large i _ _ _ ⟨j.toNat,by cases j <;> decide⟩
  simpa only [direct,scaled,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using
    (Rat.cast_le (K:=ℝ)).mpr hu

#print axioms run_rate
#print axioms direct_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
