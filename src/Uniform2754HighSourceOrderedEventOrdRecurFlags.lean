import Uniform2754HighSourceOrderedEventOrdRecurProduct
import Uniform2754HighSourceOrderedEventOrdRecurFull

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

theorem child_pos (i : C) :
    i ∈ Anchor.child t ↔ 6 ≤ remAt (t+1031) i ∧ remAt (t+1031) i ≤ 9 := by
  have h (n : ℕ) (hn : n < 2049) :
      remAt (t+1031) i = n+1 ↔ t+1031-i = (n:C) := rem_eq _ _ hn
  simp only [Anchor.child,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · rw [show remAt (t+1031) (t+1023) = 8+1 from
        (rem_eq _ _ (by decide : 8 < 2049)).mpr (by push_cast; ring)]; decide
    · rw [show remAt (t+1031) (t+1024) = 7+1 from
        (rem_eq _ _ (by decide : 7 < 2049)).mpr (by push_cast; ring)]; decide
    · rw [show remAt (t+1031) (t+1025) = 6+1 from
        (rem_eq _ _ (by decide : 6 < 2049)).mpr (by push_cast; ring)]; decide
    · rw [show remAt (t+1031) (t+1026) = 5+1 from
        (rem_eq _ _ (by decide : 5 < 2049)).mpr (by push_cast; ring)]; decide
  · rintro ⟨hl,hu⟩
    rcases (show remAt (t+1031) i = 9 ∨ remAt (t+1031) i = 8 ∨
      remAt (t+1031) i = 7 ∨ remAt (t+1031) i = 6 by omega) with e|e|e|e
    · have he := (h 8 (by decide)).mp e; push_cast at he; left; linear_combination -he
    · have he := (h 7 (by decide)).mp e; push_cast at he; right; left; linear_combination -he
    · have he := (h 6 (by decide)).mp e; push_cast at he; right; right; left; linear_combination -he
    · have he := (h 5 (by decide)).mp e; push_cast at he; right; right; right; linear_combination -he

theorem same_pos (e i j : C) (h : remAt e i = remAt e j) : i = j := by
  unfold remAt at h
  have he := congrArg (fun n : ℕ => (n:C)) (Nat.succ.inj h)
  simp only [ZMod.natCast_zmod_val] at he
  exact sub_right_inj.mp he

theorem grid_root (hf : Aligned x t) (i : C) :
    (d.grid x t i).flag = .root ↔ i ∈ pair x := by
  rw [pair_positions]
  by_cases hr : remAt (x+34) i ≤ 69
  · rw [d.active x t hf true i (by change remAt (x+34) i ≤ 969; omega)]
    have h : (d.cell true (remAt (x+34) i)).flag = a.flag true (remAt (x+34) i) := by
      unfold cell
      rw [if_pos (show remAt (x+34) i ≤ size true from hr)]
      unfold zone
      split_ifs <;> rfl
    simp only [endAt,if_true,h,flag,Bool.or_eq_true,beq_iff_eq]
    split_ifs <;> simp_all
  · have hz : ∀ n, (d.cell false n).flag ≠ .root := by
      intro n
      unfold cell zone
      split_ifs <;> simp [raw,flag,scaled,anchor,basic,flat] <;> split_ifs <;> simp
    simp only [grid]
    split
    · apply iff_of_false _ (by omega)
      unfold cell
      rw [if_neg (show ¬remAt (x+34) i ≤ size true from hr)]
      split_ifs <;> simp [scaled,anchor,basic,flat]
    split
    · exact iff_of_false (hz _) (by omega)
    · exact iff_of_false (by simp [basic,flat]) (by omega)

structure Facts (d : Layout a) (x t i : C) (j : Bool) : Prop where
  root : i ∈ pair x → j = true
  miss : a.met = false → i = x+1 ∨ i = x-1 ∨ i = x+3 → j = false
  quiet : a.busy = false → i ∈ Anchor.child t → j = false
  hit : a.met = true → a.busy = true → remAt (t+1031) i = a.hit → j = true
  anchor : ∀ b, remAt (endAt x t b) i = d.pos b → j = false
  full : d.fb = true → 913 ≤ remAt (t+1031) i → remAt (t+1031) i ≤ 915 → j = true

theorem facts_ok {i : C} {j : Bool} (h : d.Facts x t i j) :
    (d.grid x t i).flag.ok j = true := by
  have hcell (b : Bool) : (d.cell b (remAt (endAt x t b) i)).flag.ok j = true := by
    let n := remAt (endAt x t b) i
    have hv : (a.flag b n).ok j = true := by
      cases b
      · change (a.flag false (remAt (t+1031) i)).ok j = true
        simp only [flag,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq,
          Bool.not_eq_true',beq_iff_eq]
        split_ifs with hw hq hy
        · rw [h.quiet hq ((child_pos _ _).mpr hw)]; rfl
        · rw [h.hit hy.1 (by cases he : a.busy <;> simp_all) hy.2]; rfl
        · rfl
        · rfl
      · change (a.flag true (remAt (x+34) i)).ok j = true
        simp only [flag,if_true,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
        split_ifs with hr hg
        · rw [h.root ((pair_positions _ _).mpr hr)]; rfl
        · have he : i = x+1 ∨ i = x-1 ∨ i = x+3 := by
            rcases hg.2 with ((e|e)|e)
            · have hh := (rem_eq _ _ (by decide : 35 < 2049)).mp e
              push_cast at hh; right; left; linear_combination -hh
            · have hh := (rem_eq _ _ (by decide : 33 < 2049)).mp e
              push_cast at hh; left; linear_combination -hh
            · have hh := (rem_eq _ _ (by decide : 31 < 2049)).mp e
              push_cast at hh; right; right; linear_combination -hh
          rw [h.miss hg.1 he]; rfl
        · rfl
    change (d.cell b n).flag.ok j = true
    unfold cell
    split
    · unfold zone; split_ifs <;> exact hv
    split
    · rfl
    split
    · rename_i he
      rw [h.anchor b he]; rfl
    split
    · rename_i he
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at he
      obtain ⟨⟨⟨fb,rfl⟩,hl⟩,hu⟩ := he
      rw [h.full fb hl hu]; rfl
    · rfl
  simp only [grid]
  split
  · exact hcell true
  split
  · exact hcell false
  · rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
