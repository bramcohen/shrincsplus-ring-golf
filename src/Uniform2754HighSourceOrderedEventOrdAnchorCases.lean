import Uniform2754HighSourceOrderedEventOrdArcSlice

/-!
Choose at most one quiet site on each of two disjoint arcs. An arc
without a quiet site contributes its entire length to the kid count.
One occupied child-window site suffices for the busy case.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Anchor
open Finset
noncomputable section
local notation "C" => ZMod 2049

structure Arcs (x : C) where
  left : Finset C
  right : Finset C
  separate : Disjoint left right
  off : Disjoint (left ∪ right) (pair x)
  left_size : left.card = 900
  right_size : right.card = 900

def child (t : C) : Finset C := {t+1023,t+1024,t+1025,t+1026}

structure Choice {x : C} (a : Arcs x) (t : C) where
  I : Finset C
  J : Finset C
  Y : Finset C
  left : I ⊆ a.left
  right : J ⊆ a.right
  busy : Y ⊆ child t
  single : I.card ≤ 1 ∧ J.card ≤ 1 ∧ Y.card ≤ 1
  quiet : Y = ∅ → J = ∅

variable {x t : C} {a : Arcs x} (d : Choice a t)

def length := (if d.I = ∅ then 900 else 0 : ℕ) +
  (if d.Y = ∅ then 0 else if d.J = ∅ then 900 else 0)

structure Realized (K : Finset C) : Prop where
  free : Disjoint (d.I ∪ d.J) (K ∪ pair x)
  present : d.Y ⊆ K ∪ pair x
  quiet : d.Y = ∅ → Disjoint (child t) (K ∪ pair x)
  full : d.Y ≠ ∅ → d.J = ∅ → a.right ⊆ K
  count : length d ≤ K.card

theorem select (a : Arcs x) (t : C) (K : Finset C) :
    ∃ d : Choice a t, Realized d K := by
  classical
  have pick (A : Finset C) (h : A ⊆ a.left ∪ a.right) :
      ∃ I : Finset C, I ⊆ A ∧ I.card ≤ 1 ∧ Disjoint I (K ∪ pair x) ∧ (I = ∅ → A ⊆ K) := by
    by_cases hh : A ⊆ K
    · exact ⟨∅,empty_subset _,by simp,by simp,fun _ => hh⟩
    obtain ⟨z,hz,hk⟩ := not_subset.mp hh
    refine ⟨{z},singleton_subset_iff.mpr hz,by simp,?_,by simp⟩
    exact disjoint_singleton_left.mpr (fun e =>
      (mem_union.mp e).elim hk (disjoint_left.mp a.off (h hz)))
  obtain ⟨I,hi,hi',hf,hc⟩ := pick a.left subset_union_left
  by_cases hh : Disjoint (child t) (K ∪ pair x)
  · refine ⟨⟨I,∅,∅,hi,empty_subset _,empty_subset _,⟨hi',by simp⟩,by simp⟩,
      by simpa using hf,empty_subset _,fun _ => hh,by simp,?_⟩
    simp only [length,if_true,add_zero]
    split
    · rw [← a.left_size]; exact card_le_card (hc ‹_›)
    · exact Nat.zero_le _
  obtain ⟨z,hz,hk⟩ := not_disjoint_iff.mp hh
  obtain ⟨J,hj,hj',hg,hd⟩ := pick a.right subset_union_right
  refine ⟨⟨I,J,{z},hi,hj,singleton_subset_iff.mpr hz,⟨hi',hj',by simp⟩,by simp⟩,
    disjoint_union_left.mpr ⟨hf,hg⟩,singleton_subset_iff.mpr hk,by simp,fun _ => hd,?_⟩
  simp only [length,singleton_ne_empty,if_false]
  by_cases ei : I = ∅ <;> by_cases ej : J = ∅ <;> simp only [ei,ej,if_true,if_false,zero_add,add_zero]
  · have h := card_le_card (union_subset (hc ei) (hd ej))
    rwa [card_union_of_disjoint a.separate,a.left_size,a.right_size] at h
  · rw [← a.left_size]; exact card_le_card (hc ei)
  · rw [← a.right_size]; exact card_le_card (hd ej)
  · exact Nat.zero_le _

def possible (i : C) (b : Bool) :=
  (i ∈ pair x ∪ d.Y → b = true) ∧
  (d.Y ≠ ∅ → d.J = ∅ → i ∈ a.right → b = true) ∧
  (i ∈ d.I ∪ d.J → b = false) ∧ (d.Y = ∅ → i ∈ child t → b = false)

theorem admissible {K : Finset C} (h : Realized d K) (i : C) :
    possible d i (decide (i ∈ K ∪ pair x)) := by
  refine ⟨fun hi => decide_eq_true ?_,
    fun hy hj hi => decide_eq_true (mem_union_left _ (h.full hy hj hi)),
    fun hi => decide_eq_false (disjoint_left.mp h.free hi),
    fun he hi => decide_eq_false (disjoint_left.mp (h.quiet he) hi)⟩
  exact (mem_union.mp hi).elim (mem_union_right _) (fun e => h.present e)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Anchor
