import Uniform2754HighSourceOrderedEventOrdRecurEnvelope
import Uniform2754HighSourceOrderedEventOrdAnchorCases

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
open Finset
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000

/-- One-based distance to the last site of a zone, counting backwards. -/
def remAt (e i : C) := (e-i).val+1

theorem rem_bounds (e i : C) : 1 ≤ remAt e i ∧ remAt e i ≤ 2049 :=
  ⟨Nat.succ_pos _, ZMod.val_lt _⟩

theorem rem_eq (e i : C) {n : ℕ} (hn : n < 2049) :
    remAt e i = n+1 ↔ e-i = (n:C) := by
  unfold remAt
  rw [Nat.succ.injEq]
  constructor
  · intro h
    rw [← h,ZMod.natCast_zmod_val]
  · intro h
    rw [h,ZMod.val_natCast_of_lt hn]

theorem rem_step (e i : C) :
    remAt e (i+1) = if remAt e i = 1 then 2049 else remAt e i - 1 := by
  have hb := rem_bounds e i
  unfold remAt at *
  split
  · rename_i h
    have hz : e-i = 0 := by
      have he : (e-i).val = 0 := by omega
      simpa [he] using (ZMod.natCast_zmod_val (e-i)).symm
    rw [show e-(i+1) = -1 by linear_combination hz]
    decide
  · have he : e-(i+1) = (((e-i).val-1 : ℕ) : C) := by
      rw [Nat.cast_sub (by omega : 1 ≤ (e-i).val),Nat.cast_one,ZMod.natCast_zmod_val]
      abel
    rw [he,ZMod.val_natCast_of_lt (by omega : (e-i).val - 1 < 2049)]
    omega

theorem rem_separate {x t : C} (hf : Aligned x t) (i : C) :
    969 < remAt (x+34) i ∨ 915 < remAt (t+1031) i := by
  obtain ⟨d,hd,hd',he⟩ := hf.1
  let r := (x+34-i).val
  let w := (t+1031-i).val
  have hr : (r:C) = x+34-i := ZMod.natCast_zmod_val _
  have hw : (w:C) = t+1031-i := ZMod.natCast_zmod_val _
  have e : (((d : ℤ) - 26 + r - w : ℤ) : C) = 0 := by
    push_cast
    linear_combination -he + hr - hw
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp e
  change 969 < r+1 ∨ 915 < w+1
  by_cases hh : 0 < q <;> omega

def band (e : C) (n : ℕ) : Finset C :=
  (Ico n (n+900)).image (fun j : ℕ => e - (j:C))

theorem mem_band {e i : C} {n : ℕ} (hn : n+900 ≤ 2049) :
    i ∈ band e n ↔ n < remAt e i ∧ remAt e i ≤ n+900 := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [mem_Ico] at hj
    unfold remAt
    rw [sub_sub_cancel,ZMod.val_natCast_of_lt (by omega : j < 2049)]
    omega
  · intro h
    unfold remAt at h
    exact mem_image.mpr ⟨(e-i).val,mem_Ico.mpr (by omega),by rw [ZMod.natCast_zmod_val,sub_sub_cancel]⟩

theorem card_band (e : C) {n : ℕ} (hn : n+900 ≤ 2049) : (band e n).card = 900 := by
  unfold band
  rw [card_image_of_injOn,Nat.card_Ico]
  · omega
  · intro i hi j hj h
    have he := congrArg ZMod.val (sub_right_inj.mp h)
    rw [ZMod.val_natCast_of_lt ((mem_Ico.mp hi).2.trans_le hn),
      ZMod.val_natCast_of_lt ((mem_Ico.mp hj).2.trans_le hn)] at he
    exact he

theorem pair_positions (x i : C) :
    i ∈ pair x ↔ remAt (x+34) i = 35 ∨ remAt (x+34) i = 33 := by
  simp only [pair,mem_insert,mem_singleton,rem_eq _ _ (by decide : 34 < 2049),
    rem_eq _ _ (by decide : 32 < 2049)]
  push_cast
  constructor
  · rintro (rfl|rfl)
    · left; ring
    · right; ring
  · rintro (h|h)
    · left; linear_combination -h
    · right; linear_combination -h

def arcs {x t : C} (hf : Aligned x t) : Anchor.Arcs x where
  left := band (x+34) 69
  right := band (t+1031) 15
  left_size := card_band _ (by decide)
  right_size := card_band _ (by decide)
  separate := by
    apply disjoint_left.mpr
    intro i hi hj
    rw [mem_band (by decide)] at hi hj
    have := rem_separate hf i
    omega
  off := by
    apply disjoint_left.mpr
    intro i hi hj
    rw [mem_union,mem_band (by decide),mem_band (by decide)] at hi
    rw [pair_positions] at hj
    have := rem_separate hf i
    omega

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
