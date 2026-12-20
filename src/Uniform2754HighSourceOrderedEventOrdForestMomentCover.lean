import Uniform2754HighSourceOrderedEventOrdForestMomentGrid
import Uniform2754HighSourceOrderedEventOrdForestMomentLocal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
open Finset
open Date (Aligned pair)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate band mem_band card_band pair_positions arcs)
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

theorem child_pos (i : C) :
    i ∈ Date.Anchor.child t ↔ 6 ≤ remAt (t+1031) i ∧ remAt (t+1031) i ≤ 9 := by
  have h (n : ℕ) (hn : n < 2049) :
      remAt (t+1031) i = n+1 ↔ t+1031-i = (n:C) := rem_eq _ _ hn
  simp only [Date.Anchor.child,mem_insert,mem_singleton]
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
  quiet : a.busy = false → i ∈ Date.Anchor.child t → j = false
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

theorem cover (hf : Aligned x t) (i : C) (b n m : Bool)
    (hb : d.Facts x t i (b || decide (i ∈ pair x)))
    (hn : d.Facts x t (i+1) n) (hm : d.Facts x t (i+1+1) m) :
    (a.table d.fb (d.grid x t)).allow i b (decide (i ∈ pair x)) n m := by
  refine ⟨?_,d.facts_ok _ _ hn,d.facts_ok _ _ hm⟩
  unfold Cell.allows
  simp only [Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,d.facts_ok _ _ hb⟩
  apply Bool.eq_iff_iff.mpr
  simp [d.grid_root x t hf]

theorem good (hf : Aligned x t) (hy : a.busy = false) (i : C) (hi : i ∈ Date.Anchor.child t) :
    (d.grid x t i).good = true := by
  obtain ⟨hl,hu⟩ := (child_pos t i).mp hi
  rw [d.active x t hf false i (by change remAt (t+1031) i ≤ 915; omega)]
  rw [d.inside false (by change remAt (t+1031) i < 15; omega)]
  simp [raw,hy,endAt,hl,hu]

def noAnchor (a : Input) : Layout a := ⟨fun _ => 0,fun _ => .inl rfl⟩

theorem free_facts (hm : a.met = false) {i : C} {j : Bool}
    (h : Local.Allowed x t a.busy i j) : (noAnchor a).Facts x t i j := by
  refine ⟨h.1.1,fun _ => h.1.2 trivial,h.2,?_,?_,?_⟩
  · simp [hm]
  · intro b he
    have hh := rem_bounds (endAt x t b) i
    change remAt (endAt x t b) i = 0 at he
    omega
  · simp [fb,hm]

def mask (x : C) : Finset C := univ.filter fun i => 69 < remAt (x+34) i

theorem mask_covers : ∀ i : ℕ, 95 ≤ i → i ≤ 1954 → x + ↑i ∈ mask x := by
  intro i hl hu
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have he : x+34-(x+(i:C)) = ((2083-i : ℕ):C) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hz : (2049:C) = 0 := by decide
    linear_combination -hz
  rw [(rem_eq _ _ (by omega : 2083-i < 2049)).mpr he]
  omega

theorem mask_disc (i : C) :
    ((noAnchor a).grid x t i).disc = if i ∈ mask x then a.disc else 1 := by
  by_cases hh : remAt (x+34) i ≤ 69
  · simp [mask,not_lt.mpr hh,grid,show remAt (x+34) i ≤ 969 by omega,cell,size,
      noAnchor,hh,zone,raw]
    split <;> rfl
  · have hr := (rem_bounds (x+34) i).1
    have hw := (rem_bounds (t+1031) i).1
    simp only [mask,mem_filter,mem_univ,true_and,if_pos (not_le.mp hh),grid]
    unfold cell zone
    split_ifs <;> first | rfl | simp [noAnchor,size] at * <;> omega

theorem few_bad (hm : a.met = false) :
    (a.table (noAnchor a).fb ((noAnchor a).grid x t)).bad.card ≤ 247 := by
  let f (e : C) (n : ℕ) := (range n).image (fun j : ℕ => e - (j:C))
  have hs (e i : C) (n : ℕ) (h : remAt e i ≤ n) : i ∈ f e n :=
    mem_image.mpr ⟨(e-i).val,mem_range.mpr h,by rw [ZMod.natCast_zmod_val,sub_sub_cancel]⟩
  have hb : (a.table (noAnchor a).fb ((noAnchor a).grid x t)).bad ⊆
      f (x+34) 69 ∪ f (t+1031) 15 := by
    intro i hi
    by_cases hr : remAt (x+34) i ≤ 69
    · exact mem_union_left _ (hs _ _ _ hr)
    by_cases hw : remAt (t+1031) i ≤ 15
    · exact mem_union_right _ (hs _ _ _ hw)
    have hh := (mem_filter.mp hi).2
    have ht : ((noAnchor a).grid x t i).good = true := by
      simp [grid,cell,noAnchor,basic,flat,fb,hm,size,hr,hw,
        show remAt (x+34) i ≠ 0 by omega,show remAt (t+1031) i ≠ 0 by omega]
    exact (hh ht).elim
  have hc (e : C) (n : ℕ) : (f e n).card ≤ n := card_image_le.trans (card_range n).le
  exact (card_le_card hb).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (hc _ _) (hc _ _)).trans (by decide)))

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

theorem unique_index (e : C) (S : Finset C) (hs : S.card ≤ 1) :
    ∃ n : ℕ, (n = 0 ↔ S = ∅) ∧ (∀ i, remAt e i = n ↔ i ∈ S) := by
  by_cases h : S = ∅
  · subst S
    refine ⟨0,by simp,fun i => ?_⟩
    have hn := (rem_bounds e i).1
    simp [show remAt e i ≠ 0 by omega]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hs
      (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
    have hn := (rem_bounds e i).1
    refine ⟨remAt e i,by simp [show remAt e i ≠ 0 by omega],fun j => ?_⟩
    rw [mem_singleton]
    exact ⟨same_pos e j i,fun h => by rw [h]⟩

structure Match {x t : C} {hf : Aligned x t} (p : Date.Anchor.Choice (arcs hf) t)
    (d : Layout a) : Prop where
  met : a.met = true
  busy : a.busy = true ↔ p.Y ≠ ∅
  left : d.pos true = 0 ↔ p.I = ∅
  right : d.pos false = 0 ↔ p.J = ∅
  valid : ∀ i j, Date.Anchor.possible p i j → d.Facts x t i j

theorem choose_layout (hf : Aligned x t) (p : Date.Anchor.Choice (arcs hf) t)
    (date : Fin 15) :
    ∃ n : ℕ, (n = 0 ∨ 6 ≤ n ∧ n ≤ 9) ∧
      ∃ d : Layout ⟨date,true,n⟩, Match p d := by
  obtain ⟨l,hl,il⟩ := unique_index (x+34) p.I p.single.1
  obtain ⟨r,hr,ir⟩ := unique_index (t+1031) p.J p.single.2.1
  obtain ⟨n,hn,iy⟩ := unique_index (t+1031) p.Y p.single.2.2
  have hy : n = 0 ∨ 6 ≤ n ∧ n ≤ 9 := by
    by_cases h : n = 0
    · exact .inl h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mt hn.mpr h)
    exact .inr ((iy i).mpr hi ▸ (child_pos t i).mp (p.busy hi))
  refine ⟨n,hy,?_⟩
  let u : Input := ⟨date,true,n⟩
  have hb : u.busy = true ↔ p.Y ≠ ∅ := by simp [busy,u,← hn]
  let layout : Layout u := {
    pos := fun b => if b then l else r
    valid := by
      intro b
      cases b
      · change r = 0 ∨ 15 < r ∧ r ≤ 915 ∧ true = true ∧ (false = true ∨ u.busy = true)
        by_cases e : r = 0
        · exact .inl e
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mt hr.mpr e)
        have hz := (mem_band (by decide : 15+900 ≤ 2049)).mp (p.right hi)
        rw [(ir i).mpr hi] at hz
        exact .inr ⟨hz.1,hz.2,rfl,.inr (hb.mpr (mt p.quiet (mt hr.mpr e)))⟩
      · change l = 0 ∨ 69 < l ∧ l ≤ 969 ∧ true = true ∧ (true = true ∨ u.busy = true)
        by_cases e : l = 0
        · exact .inl e
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mt hl.mpr e)
        have hz := (mem_band (by decide : 69+900 ≤ 2049)).mp (p.left hi)
        rw [(il i).mpr hi] at hz
        exact .inr ⟨hz.1,hz.2,rfl,.inl rfl⟩ }
  refine ⟨layout,rfl,hb,hl,hr,?_⟩
  intro i j hj
  refine ⟨fun h => hj.1 (mem_union_left _ h),by simp,?_,?_,?_,?_⟩
  · intro he
    exact hj.2.2.2 (by by_contra h; exact Bool.false_ne_true (he.symm.trans (hb.mpr h)))
  · intro _ _ h
    exact hj.1 (mem_union_right _ ((iy i).mp h))
  · intro b h
    apply hj.2.2.1
    cases b
    · exact mem_union_right _ ((ir i).mp h)
    · exact mem_union_left _ ((il i).mp h)
  · intro h hl' hu'
    have hz := layout.fb_met h
    exact hj.2.1 (hb.mp hz.2.1) (hr.mp hz.2.2.2)
      ((mem_band (by decide : 15+900 ≤ 2049)).mpr ⟨by omega,hu'⟩)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
