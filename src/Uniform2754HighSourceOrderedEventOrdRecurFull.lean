import Uniform2754HighSourceOrderedEventOrdRecurGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

theorem kid_check (h : a.checks = true) :
    a.check true {basic a with flag := .kid, good := false} (basic a) .any = true := by
  have ht := a.ignore_price (fb' := true) (basic_ok h)
  simp only [check,Bool.and_eq_true,both_iff] at ht ⊢
  refine ⟨ht.1,fun k r => ?_⟩
  cases k <;> cases r <;> simp [Cell.allows,Flag.ok]
  have hu := ht.2 true false
  simpa [Cell.allows,basic,flat,Flag.ok,link,weight,upper] using hu

theorem fall_check (h : a.checks = true) (hb : d.fb = true) :
    let f := {basic a with flag := Flag.kid,good := true}
    a.check true f f .kid = true := by
  obtain ⟨hm,hy,_⟩ := d.fb_met hb
  have hh := a.flat_of h
  simp only [flatChecks,hm,hy,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
  simpa [basic,disc,hm] using hh.2.2.2

theorem full_ok (h : a.checks = true) (hf : Aligned x t) (i : C)
    (hb : d.fb = true) (hi : remAt (t+1031) i = 915) :
    a.Here (d.grid x t) d.fb i := by
  have hj : remAt (t+1031) (i+1) = 914 := by rw [rem_step,hi]; decide
  have hk : remAt (t+1031) (i+1+1) = 913 := by rw [rem_step,hj]; decide
  have hu := (d.fb_met hb).2.2.2
  unfold Here
  rw [hb,d.active x t hf false i (by change remAt (t+1031) i ≤ 915; omega),
    d.active x t hf false (i+1) (by change remAt (t+1031) (i+1) ≤ 915; omega),
    d.active x t hf false (i+1+1) (by change remAt (t+1031) (i+1+1) ≤ 915; omega)]
  simp only [endAt,Bool.false_eq_true,if_false,hi,hj,hk]
  have ht := d.fall_check h hb
  rw [show d.cell false 915 = {basic a with flag := .kid,good := true} by simp [cell,hb,hu,size]]
  apply a.replace_next (e' := d.cell false 914)
    (c := {basic a with flag := .kid,good := true}) ht <;> simp [cell,hb,hu,size]

theorem rest_ok (h : a.checks = true) (hf : Aligned x t) (b : Bool) (i : C)
    (hl : size b < remAt (endAt x t b) i)
    (hu : remAt (endAt x t b) i ≤ size b + 900)
    (hp : d.pos b < remAt (endAt x t b) i) :
    a.Here (d.grid x t) d.fb i := by
  let n := remAt (endAt x t b) i
  have hs : 15 ≤ size b := by cases b <;> decide
  have hn : remAt (endAt x t b) (i+1) = n-1 := by
    rw [rem_step,if_neg (by omega)]
  have hv : (d.grid x t (i+1)).vec = a.base := by
    rw [d.active x t hf b (i+1) (by unfold n at *; omega),hn]
    apply d.normal_vec
    · unfold n; omega
    · unfold n; omega
    · intro he
      rcases d.valid b with h|h
      · exact h
      · unfold n at *; omega
  have hc := d.active x t hf b i hu
  unfold cell at hc
  rw [if_neg (not_le.mpr hl),if_neg (not_lt.mpr hp.le),if_neg hp.ne'] at hc
  split at hc
  · rename_i he
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at he
    obtain ⟨⟨⟨hb,rfl⟩,_⟩,_⟩ := he
    simp only [endAt,Bool.false_eq_true,if_false] at hc
    by_cases hi : remAt (t+1031) i = 915
    · exact d.full_ok x t h hf i hb hi
    simp only [beq_eq_false_iff_ne.mpr hi] at hc
    unfold Here
    rw [hb,hc]
    exact a.replace_next (kid_check h) hv (fun _ _ => rfl) (fun _ _ => rfl)
  · exact d.plain x t h i hc hv

theorem part_ok (h : a.checks = true) (hf : Aligned x t) (b : Bool) (i : C)
    (hi : remAt (endAt x t b) i ≤ size b + 900) :
    a.Here (d.grid x t) d.fb i := by
  by_cases hz : remAt (endAt x t b) i ≤ size b
  · exact a.zone_here b _ _ h (d.zone_ok x t hf h b) d.fb (fun hb => (d.fb_met hb).2.1) i hz
  by_cases hp : remAt (endAt x t b) i ≤ d.pos b
  · exact d.paid_ok x t h hf b i (by omega) hp
  · exact d.rest_ok x t h hf b i (by omega) hi (by omega)

theorem verified (h : a.checks = true) (hf : Aligned x t) :
    a.Grid d.fb (d.grid x t) := by
  intro i
  by_cases hr : remAt (x+34) i ≤ 969
  · exact d.part_ok x t h hf true i hr
  by_cases hw : remAt (t+1031) i ≤ 915
  · exact d.part_ok x t h hf false i hw
  exact d.outside_ok x t h i (by omega) (by omega)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
