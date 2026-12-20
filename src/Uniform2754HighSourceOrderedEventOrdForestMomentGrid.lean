import Uniform2754HighSourceOrderedEventOrdForestMomentLayout
import Uniform2754HighSourceOrderedEventOrdForestMomentFees

/-! The grid and window layout of OrdRecur, specialized to the auxiliary
moment tables. The position lemmas are shared with the main schedule. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
def envelope (x t c : ZMod 2049) : ℚ :=
  let a : Input := ⟨0,false,0⟩
  let r := (x+34-c).val+1
  let w := (t+1031-c).val+1
  if r ≤ 69 then a.env true r else if w ≤ 15 then a.env false w else a.bg
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
open Finset
open Date (Aligned pair)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate band mem_band card_band pair_positions arcs)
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
open Finset
open Date (Aligned pair)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate band mem_band card_band pair_positions arcs)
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
open Finset
open Date (Aligned pair)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate band mem_band card_band pair_positions arcs)
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

def charge (b : Bool) := if d.pos b = 0 then size b else d.pos b

def paid (b : Bool) := decide (d.pos b ≠ 0)

theorem charge_le (b : Bool) : d.charge b ≤ size b + 900 := by
  unfold charge
  have := d.pos_le b
  split <;> omega

theorem charge_pos (b : Bool) : 1 ≤ d.charge b := by
  unfold charge
  have : 1 ≤ size b := by cases b <;> decide
  split <;> omega

theorem cell_boost (b : Bool) (n : ℕ) :
    (d.cell b n).boost = if n = d.charge b then a.mult b (d.paid b) else 1 := by
  by_cases hp : d.pos b = 0
  · by_cases hn : n = size b
    · simp [hn,cell,zone,hp,charge,mult,paid]
    · simp [cell,zone,hp,charge,hn,raw]
      split_ifs <;> first | rfl | omega
  · have hl := ((d.valid b).resolve_left hp).1
    by_cases hn : n = d.pos b
    · simp [hn,cell,hp,charge,mult,paid,anchor,not_le.mpr hl]
    · simp [cell,hp,charge,hn]
      split_ifs <;> rfl

theorem grid_boost (hf : Aligned x t) (i : C) :
    (d.grid x t i).boost =
      (if remAt (x+34) i = d.charge true then a.mult true (d.paid true) else 1) *
      (if remAt (t+1031) i = d.charge false then a.mult false (d.paid false) else 1) := by
  have hr : d.charge true ≤ 969 := d.charge_le true
  have hw : d.charge false ≤ 915 := d.charge_le false
  have hs := rem_separate hf i
  simp only [grid]
  split
  · rw [cell_boost,if_neg (show remAt (t+1031) i ≠ d.charge false by omega),mul_one]
  rw [if_neg (show remAt (x+34) i ≠ d.charge true by omega),one_mul]
  split
  · exact d.cell_boost _ _
  · rw [if_neg (by omega)]; rfl

theorem single (e : C) (b : Bool) (w : ℚ) :
    (∏ i, if remAt e i = d.charge b then w else 1) = w := by
  have hp := d.charge_pos b
  have hl := d.charge_le b
  have hh : size b ≤ 69 := by cases b <;> decide
  have he (i : C) : remAt e i = d.charge b ↔ e-((d.charge b-1 : ℕ):C) = i := by
    have hx := rem_eq e i (by omega : d.charge b-1 < 2049)
    rw [Nat.sub_add_cancel hp] at hx
    rw [hx]
    constructor <;> intro h <;> linear_combination h
  simp_rw [he]
  simp

theorem product (hf : Aligned x t) :
    (∏ i, (d.grid x t i).boost) =
      a.mult true (d.paid true) * a.mult false (d.paid false) := by
  simp_rw [d.grid_boost x t hf]
  rw [prod_mul_distrib,d.single,d.single]

theorem near (b : Bool) {n : ℕ} (hn : n ≤ size b) :
    (d.cell b n).near = max 0 (a.env b n - a.bg) := by
  unfold cell
  rw [if_pos hn]
  split
  · unfold zone; split <;> rfl
  · rfl

theorem near_pos (i : C) : 0 ≤ (d.grid x t i).near := by
  have hh (b : Bool) (n : ℕ) : 0 ≤ (d.cell b n).near := by
    by_cases h : n ≤ size b
    · rw [d.near b h]; exact le_max_left _ _
    · unfold cell
      rw [if_neg h]
      split_ifs <;> exact le_rfl
  simp only [grid]
  split_ifs <;> first | exact hh _ _ | exact le_rfl

theorem bg_bound (hf : Aligned x t) (i : C) :
    envelope x t i ≤ (d.grid x t i).near + a.bg := by
  have hr := d.near_pos x t i
  unfold envelope
  dsimp only
  split
  · rename_i h
    rw [d.active x t hf true i (by change remAt (x+34) i ≤ 969; unfold remAt; omega),
      d.near true (by exact h)]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  split
  · rename_i _ h
    rw [d.active x t hf false i (by change remAt (t+1031) i ≤ 915; unfold remAt; omega),
      d.near false (by exact h)]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  · apply le_add_of_nonneg_of_le hr
    exact le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
