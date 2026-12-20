import Uniform2754HighSourceOrderedEventOrdRecurFlags

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
open Finset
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

theorem good (hf : Aligned x t) (hy : a.busy = false) (i : C) (hi : i ∈ Anchor.child t) :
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
