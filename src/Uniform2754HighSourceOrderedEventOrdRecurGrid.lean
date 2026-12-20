import Uniform2754HighSourceOrderedEventOrdRecurLayout

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

theorem pos_le (b : Bool) : d.pos b ≤ size b + 900 := by
  rcases d.valid b with h|h
  · omega
  · exact h.2.1

theorem fb_met (h : d.fb = true) : a.met = true ∧ a.busy = true ∧
    d.pos true = 0 ∧ d.pos false = 0 := by
  simpa only [fb,Bool.and_eq_true,beq_iff_eq,and_assoc] using h

theorem basic_ok (h : a.checks = true) :
    a.check false (basic a) (basic a) .any = true := by
  have hh := a.flat_of h
  simp only [flatChecks,Bool.and_eq_true] at hh
  exact hh.1.2

theorem plain (h : a.checks = true) (i : C) (hc : d.grid x t i = basic a)
    (hn : (d.grid x t (i+1)).vec = a.base) :
    a.Here (d.grid x t) d.fb i := by
  unfold Here
  rw [hc]
  have hh := a.replace_next (e' := d.grid x t (i+1))
    (f' := (d.grid x t (i+1+1)).flag) (basic_ok h) hn (fun _ _ => rfl) (fun _ _ => rfl)
  cases he : d.fb
  · exact hh
  · have hm := (d.fb_met he).1
    have u := a.ignore_price (fb' := true) hh
    simpa only [basic,flat,hm,Bool.not_true] using u

theorem normal_vec (b : Bool) {n : ℕ} (hn : size b ≤ n) (hp : d.pos b ≤ n)
    (he : size b = n → d.pos b = 0) : (d.cell b n).vec = a.base := by
  by_cases h : size b = n
  · subst n
    simp [cell,he rfl,zone]
  · unfold cell
    rw [if_neg (by omega),if_neg (by omega)]
    split_ifs <;> rfl

theorem outside_ok (h : a.checks = true) (i : C)
    (hr : 969 < remAt (x+34) i) (hw : 915 < remAt (t+1031) i) :
    a.Here (d.grid x t) d.fb i := by
  apply d.plain x t h i (by simp [grid,not_le.mpr hr,not_le.mpr hw])
  have hp := d.pos_le true
  have hq := d.pos_le false
  simp only [size,if_true,Bool.false_eq_true,if_false] at hp hq
  simp only [grid]
  rw [rem_step,rem_step,if_neg (show remAt (x+34) i ≠ 1 by omega),
    if_neg (show remAt (t+1031) i ≠ 1 by omega)]
  split
  · apply d.normal_vec <;> (try simp [size]) <;> omega
  split
  · apply d.normal_vec <;> (try simp [size]) <;> omega
  · rfl

theorem edge_of (h : a.checks = true) (b : Bool) (hp : 0 < d.pos b) :
    a.edge b = true := by
  obtain ⟨_,_,hm,hb⟩ := (d.valid b).resolve_left (by omega)
  have hh := a.flat_of h
  simp only [flatChecks,hm,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
  cases b
  · have hy := hb.resolve_left (by decide)
    simp only [hy,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
    exact hh.2.2.1
  · exact hh.2.1

theorem paid_ok (h : a.checks = true) (hf : Aligned x t) (b : Bool) (i : C)
    (hl : size b < remAt (endAt x t b) i)
    (hp : remAt (endAt x t b) i ≤ d.pos b) :
    a.Here (d.grid x t) d.fb i := by
  let n := remAt (endAt x t b) i
  have hn : 1 < n := by
    have : 15 ≤ size b := by cases b <;> decide
    unfold n; omega
  have hp' : d.pos b ≠ 0 := by omega
  have hb : d.fb = false := by
    by_contra! h'
    have ht := d.fb_met (Bool.eq_true_of_not_eq_false h')
    cases b
    · exact hp' ht.2.2.2
    · exact hp' ht.2.2.1
  have he := d.edge_of h b (by omega)
  simp only [edge,Bool.and_eq_true] at he
  have hv : remAt (endAt x t b) (i+1) = n-1 := by
    rw [rem_step,if_neg (show remAt (endAt x t b) i ≠ 1 by exact hn.ne')]
  have hmax := d.pos_le b
  change size b < n at hl
  change n ≤ d.pos b at hp
  unfold Here
  rw [hb,d.active x t hf b i (by unfold n at *; omega),
    d.active x t hf b (i+1) (by omega),hv]
  change a.check false (d.cell b n) _ _ = true
  have hnext : d.cell b (n-1) = if n-1 = size b then a.raw b (size b) else a.scaled b := by
    split
    · rename_i h'
      rw [h']; simp [cell,hp']
    · simp [cell,show ¬n-1 ≤ size b by omega,show n-1 < d.pos b by omega]
  rw [hnext]
  have hcur : d.cell b n = if n = d.pos b then a.anchor b else a.scaled b := by
    by_cases heq : n = d.pos b
    · simp [cell,heq,show ¬d.pos b ≤ size b by omega]
    · simp [cell,not_le.mpr hl,heq,show n < d.pos b by omega]
  rw [hcur]
  split_ifs
  · exact a.replace_next he.1.2 rfl (fun _ h => h) (fun _ _ => rfl)
  · exact a.replace_next he.1.1.2 rfl (fun _ h => h) (fun _ _ => rfl)
  · exact a.replace_next he.1.1.1.2 rfl (fun _ h => h) (fun _ _ => rfl)
  · exact a.replace_next he.1.1.1.1 rfl (fun _ h => h) (fun _ _ => rfl)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
