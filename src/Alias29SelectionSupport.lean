import Alias29BroadCoef
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem liveFactors (f : Frame g) (hn : reduced o u f ≠ 0) (j : f.Side) :
    (g j.val.val).age b ≠ 1 ∧ ((g j.val.val).age b = 2 → f.late j.val.val = true) := by
  have e : scaled u b (o.bin j.val.val) (o.tagAt j.val.val) (f.late j.val.val) ≠ 0 := by
    intro h
    exact hn (prod_eq_zero (mem_univ j) h)
  by_cases h : j.val.val ∈ o.z
  · have hh := o.older _ h;omega
  simp only [Overlay.bin,h,if_false,scaled] at e
  constructor
  · intro a;simp [a] at e
  intro a
  cases he : f.late j.val.val <;> simp [a,he] at e ⊢
theorem supportFrame (f : Frame g) (hn : reduced o u f ≠ 0) :
    f.active.card+o.count.x ≤ Fintype.card H ∧
    Fintype.card f.Early ≤ Fintype.card H-o.count.k-o.count.x-o.count.y-o.count.z+o.count.z := by
  have ha : f.active ⊆ univ \ group b 1 g := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,fun e => ?_⟩
    have a := (mem_filter.mp e).2
    have no : ¬(g i).live=true := by rw [←Stage.atZero (o.past i),a];decide
    exact (liveFactors o f hn ⟨⟨i,hi⟩,no⟩).1 a
  constructor
  · have h := card_le_card ha
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
    have := card_le_univ (group b 1 g)
    change f.active.card + (group b 1 g).card ≤ _; omega
  let toSet : f.Early → ↥(Frame.older o ∪ o.z) := fun i =>
    ⟨i.val.val.val,by
      by_cases h : i.val.val.val ∈ o.z
      · exact mem_union_right _ h
      apply mem_union_left
      rw [Frame.olderEq]
      have t := liveFactors o f hn i.val
      exact ⟨fun a => i.val.property ((Stage.atZero (o.past _)).mp a),t.1,
        fun a => i.property (t.2 a),h⟩⟩
  have h := Fintype.card_le_of_injective toSet (by
    intro i j e
    have ee := congrArg (fun z : ↥(Frame.older o ∪ o.z) => z.val) e
    exact Subtype.ext (Subtype.ext (Subtype.ext ee)))
  rw [Fintype.card_coe] at h
  rw [← Frame.olderCard o]
  exact h.trans (card_union_le ..)
theorem supportCoef (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (a c : ℕ) (ha : a<29) (hc : c<29)
    (hp : Integer.coef (rawPoly u b (Fintype.card H) o.count) a c ≠ 0) :
    o.count.k+a+c+o.count.x ≤ Fintype.card H ∧
    a ≤ Fintype.card H-o.count.k-o.count.x-o.count.y-o.count.z+o.count.z := by
  rw [reducedAt o hu hb hq a c ha hc,atDegree] at hp
  obtain ⟨f,hf,h⟩ := exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨e,l⟩ := splitAddr o hq f a c ha (mem_filter.mp hf).2
  have t := supportFrame o f h
  rwa [f.totalCard o,e,l] at t
#print axioms supportCoef
end
end Short2755.Primary.RootGame.Alias29.Reentry
