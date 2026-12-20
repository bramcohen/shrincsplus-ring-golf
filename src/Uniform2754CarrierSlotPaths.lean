import Uniform2754CarrierSlotMenu
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Compose slot menus in mask order. Distinct physical words can be
charged to positions in a list, including lists with repeated entries. -/
namespace Uniform2754.CarrierSlot
open Finset
noncomputable section
abbrev Schedule := Fin 4 → ℕ → List Entry
abbrev Index := ℕ × ℕ × ℕ

def paths (F : Schedule) : List (Fin 4) → ℕ → List (List Entry)
  | [],_ => [[]]
  | d::ds,a => (F d a).flatMap fun x =>
      (paths F ds (a+marks x.parts)).map (List.cons x)

def invoice (i : Index) (xs : List Entry) :=
  if index xs = i then rowPrice xs else 0

def bucket (F : Schedule) (ds : List (Fin 4)) (a : ℕ) (i : Index) :=
  ((paths F ds a).map (invoice i)).sum

theorem distinct_le {α β γ : Type*} (u : α → γ) (v : β → γ) (f : α → ℚ) (g : β → ℚ)
    (S : Finset α) (L : List β) (inj : Set.InjOn u ↑S)
    (nn : ∀ b ∈ L, 0 ≤ g b) (hit : ∀ a ∈ S, ∃ b ∈ L, u a = v b ∧ f a ≤ g b) :
    ∑ a ∈ S, f a ≤ (L.map g).sum := by
  classical
  induction L generalizing S with
  | nil =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => by
      obtain ⟨b,hb,_⟩ := hit a ha
      contradiction
    simp [empty]
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons]
    have tail : ∀ c ∈ L, 0 ≤ g c := fun c hc => nn c (List.mem_cons_of_mem _ hc)
    by_cases h : ∃ a ∈ S, u a = v b ∧ f a ≤ g b
    · obtain ⟨a,ha,e,le⟩ := h
      rw [← add_sum_erase S f ha]
      refine add_le_add le (ih _ (inj.mono (erase_subset _ _)) tail ?_)
      intro c hc
      obtain ⟨ne,mem⟩ := mem_erase.mp hc
      obtain ⟨y,hy,ey,fy⟩ := hit c mem
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (ne (inj mem ha (ey.trans e.symm))).elim
      exact ⟨y,hy,ey,fy⟩
    · refine le_trans (ih S inj tail ?_) (le_add_of_nonneg_left (nn b List.mem_cons_self))
      intro a ha
      obtain ⟨y,hy,ey,fy⟩ := hit a ha
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (h ⟨a,ha,ey,fy⟩).elim
      exact ⟨y,hy,ey,fy⟩

def Positive (F : Schedule) := ∀ d a, ∀ x ∈ F d a, 0 ≤ x.price

theorem paths_nn {F : Schedule} (pos : Positive F) {ds : List (Fin 4)} {a : ℕ}
    {xs : List Entry} (h : xs ∈ paths F ds a) : 0 ≤ rowPrice xs := by
  induction ds generalizing xs a with
  | nil =>
    simp [paths] at h
    simp [h,rowPrice]
  | cons d ds ih =>
    rw [paths] at h
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,mem,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (pos d a x hx) (ih mem)

theorem bucket_le_of_keys {α : Type*} {F : Schedule} (pos : Positive F)
    (ds : List (Fin 4)) (a : ℕ) (i : Index) (S : Finset α)
    (u : α → List Layout × Sizes) (f : α → ℚ) (inj : Set.InjOn u ↑S)
    (hit : ∀ k ∈ S, ∃ xs ∈ paths F ds a, u k = word xs ∧ index xs = i ∧ rowPrice xs = f k) :
    ∑ k ∈ S, f k ≤ bucket F ds a i := by
  apply distinct_le u word f _ _ _ inj
  · intro xs hx
    unfold invoice
    split
    · exact paths_nn pos hx
    · exact le_rfl
  intro k hk
  obtain ⟨xs,hx,e,h,c⟩ := hit k hk
  exact ⟨xs,hx,e,by rw [invoice,if_pos h,c]⟩

#print axioms bucket_le_of_keys
end
end Uniform2754.CarrierSlot
