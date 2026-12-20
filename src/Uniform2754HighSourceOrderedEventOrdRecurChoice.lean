import Uniform2754HighSourceOrderedEventOrdRecurCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
open Finset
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

structure Match {x t : C} {hf : Aligned x t} (p : Anchor.Choice (arcs hf) t)
    (d : Layout a) : Prop where
  met : a.met = true
  busy : a.busy = true ↔ p.Y ≠ ∅
  left : d.pos true = 0 ↔ p.I = ∅
  right : d.pos false = 0 ↔ p.J = ∅
  valid : ∀ i j, Anchor.possible p i j → d.Facts x t i j

theorem choose_layout (hf : Aligned x t) (p : Anchor.Choice (arcs hf) t)
    (date : Fin 31) (hill : Bool) :
    ∃ n : ℕ, (n = 0 ∨ 6 ≤ n ∧ n ≤ 9) ∧
      ∃ d : Layout ⟨date,hill,true,n⟩, Match p d := by
  obtain ⟨l,hl,il⟩ := unique_index (x+34) p.I p.single.1
  obtain ⟨r,hr,ir⟩ := unique_index (t+1031) p.J p.single.2.1
  obtain ⟨n,hn,iy⟩ := unique_index (t+1031) p.Y p.single.2.2
  have hy : n = 0 ∨ 6 ≤ n ∧ n ≤ 9 := by
    by_cases h : n = 0
    · exact .inl h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mt hn.mpr h)
    exact .inr ((iy i).mpr hi ▸ (child_pos t i).mp (p.busy hi))
  refine ⟨n,hy,?_⟩
  let u : Input := ⟨date,hill,true,n⟩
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
