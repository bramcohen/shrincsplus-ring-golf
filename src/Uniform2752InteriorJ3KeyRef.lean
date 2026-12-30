import Uniform2752InteriorJ3KeyEntries

/-! The reference running maxima of a key as the sweep sees them. `keyGaps_desc`:
the gaps decrease. `bestAt_eq`, `bestZero_eq`: at every rate the reference
`bestAt` and `bestZero` of `profilesFor` are the sweep's `refB` and `refZ` of
the packed entries. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveRef

theorem keyGaps_desc (q caps0 m eta' : Nat) : (keyGaps q caps0 m eta').Pairwise fun a b => b < a := by
  unfold keyGaps
  split
  · exact List.Pairwise.nil
  · apply List.Pairwise.filter
    rw [List.pairwise_reverse]
    exact List.Pairwise.filter _ List.pairwise_lt_range

theorem full_desc (full : List (Nat × List Nat)) (gs : List Nat) (h : full.map (·.1) = gs)
    (hd : gs.Pairwise fun a b => b < a) : full.Pairwise fun a b => b.1 < a.1 := by
  rw [← h, List.pairwise_map] at hd; exact hd

theorem foldl_congr_mem {α β : Type} (f g : α → β → α) : ∀ (l : List β) (a : α),
    (∀ x ∈ l, ∀ a, f a x = g a x) → l.foldl f a = l.foldl g a := by
  intro l
  induction l with
  | nil => intro a _; rfl
  | cons x l ih =>
    intro a h
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact ih _ fun y hy => h y (by simp [hy])

theorem keyLV_tail (q caps0 i m eta' r g : Nat) (hg : g ∈ keyGaps q caps0 m eta') :
    levels i ((small q r m (demand caps0 g eta') g).getD (0, 0, 0, 0)) = keyLV q caps0 i m eta' r g := by
  have feas := mem_keyGaps q caps0 m eta' g hg
  unfold keyLV refLevels small
  rw [if_neg feas]
  rfl

theorem bestAt_eq (q r : Nat) (caps : List Nat) (i m eta' low : Nat) (full : List (Nat × List Nat))
    (hf : full.map (·.1) = keyGaps q (caps.getD 0 0) m eta') :
    bestAt i (profilesFor q r caps m eta') low (CUT + 1 - min i CUT) =
      refB (CUT + 1 - min i CUT) (keyLV q (caps.getD 0 0) i m eta') full r low := by
  unfold bestAt refB
  have hm : (full.filter fun e => decide (low ≤ e.1)).map (·.1) =
      (keyGaps q (caps.getD 0 0) m eta').filter fun g => decide (low ≤ g) := by
    rw [← hf, List.filter_map]; rfl
  rw [hm, profilesFor_eq, List.filter_map, List.foldl_map]
  apply foldl_congr_mem
  intro g hg a
  rw [keyLV_tail _ _ _ _ _ _ _ (List.mem_of_mem_filter hg)]

theorem bestZero_eq (q r : Nat) (caps : List Nat) (m eta' low : Nat) (full : List (Nat × List Nat))
    (hf : full.map (·.1) = keyGaps q (caps.getD 0 0) m eta') :
    bestZero (profilesFor q r caps m eta') low (CUT + 1 - min 0 CUT) =
      refZ (CUT + 1 - min 0 CUT) (keyLV q (caps.getD 0 0) 0 m eta') full r low := by
  unfold bestZero refZ
  rw [profilesFor_eq, List.find?_map]
  have e : (full.find? fun e => e.1 == low).map (·.1) = (keyGaps q (caps.getD 0 0) m eta').find? (· == low) := by
    rw [← hf, List.find?_map]; rfl
  cases h1 : (keyGaps q (caps.getD 0 0) m eta').find? (· == low) with
  | none =>
    rw [h1] at e
    have : full.find? (fun e => e.1 == low) = none := by simpa using e
    rw [this]
    have : (keyGaps q (caps.getD 0 0) m eta').find? ((fun e : Nat × Tail => e.1 == low) ∘ fun g =>
        (g, (small q r m (demand (caps.getD 0 0) g eta') g).getD (0, 0, 0, 0))) = none := h1
    rw [this]; rfl
  | some g =>
    rw [h1] at e
    obtain ⟨e', he', rfl⟩ : ∃ e', full.find? (fun e => e.1 == low) = some e' ∧ e'.1 = g := by
      cases h2 : full.find? (fun e => e.1 == low) with
      | none => rw [h2] at e; cases e
      | some e' => rw [h2] at e; exact ⟨e', rfl, by simpa using e⟩
    rw [he']
    have : (keyGaps q (caps.getD 0 0) m eta').find? ((fun e : Nat × Tail => e.1 == low) ∘ fun g =>
        (g, (small q r m (demand (caps.getD 0 0) g eta') g).getD (0, 0, 0, 0))) = some e'.1 := h1
    rw [this]
    exact keyLV_tail _ _ _ _ _ _ _ (List.mem_of_find?_eq_some h1)

end Uniform2752InteriorJ3
