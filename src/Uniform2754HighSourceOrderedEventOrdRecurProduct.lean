import Uniform2754HighSourceOrderedEventOrdRecurGrid
import Uniform2754HighSourceOrderedEventOrdRecurBasic

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
open Finset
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
    envelope a.date a.hill x t i ≤ (d.grid x t i).near + a.bg := by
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
    cases hm : a.met <;> by_cases he : a.date.val = 0 <;> norm_num [bg,hm,he]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
