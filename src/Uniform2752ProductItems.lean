import Uniform2752ProductPhysical

namespace Uniform2754.ChainDetailed.Product.Generated
open Uniform2754.ChainCompact Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2752ProductSupport Uniform2752ProductEdges
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
noncomputable section

/-- A fold preserves an invariant that every step preserves for members of the list. -/
theorem foldl_inv_mem {α β : Type} (P : α → Prop) (f : α → β → α) :
    ∀ (xs : List β) (a : α), P a → (∀ a, ∀ b ∈ xs, P a → P (f a b)) → P (xs.foldl f a)
  | [], _, ha, _ => ha
  | b :: bs, a, ha, h =>
      foldl_inv_mem P f bs (f a b) (h a b List.mem_cons_self ha)
        (fun a' b' hb' ha' => h a' b' (List.mem_cons_of_mem _ hb') ha')

/-- A fold whose first component counts the steps keeps an invariant indexed by that count. -/
theorem foldl_count_inv {σ β : Type} (P : ℕ → σ → Prop) (f : ℕ × σ → β → ℕ × σ)
    (hf : ∀ a b, (f a b).1 = a.1 + 1) (N : ℕ)
    (hstep : ∀ t acc, ∀ b, t < N → P t acc → P (t + 1) (f (t, acc) b).2) :
    ∀ (xs : List β) (t : ℕ) (acc : σ), t + xs.length ≤ N → P t acc →
      P (xs.foldl f (t, acc)).1 (xs.foldl f (t, acc)).2
  | [], _, _, _, h => h
  | b :: bs, t, acc, hlen, h => by
      have he : f (t, acc) b = (t + 1, (f (t, acc) b).2) := by
        rw [← hf (t, acc) b]
      simp only [List.foldl_cons]
      rw [he]
      exact foldl_count_inv P f hf N hstep bs (t + 1) _
        (by simp only [List.length_cons] at hlen; omega)
        (hstep t acc b (by simp only [List.length_cons] at hlen; omega) h)

theorem polyStep_length (a b : ℕ) (p : List ℕ) : (polyStep a b p).length = p.length + 1 := by
  unfold polyStep
  simp [List.length_zipWith]

theorem polyPow_length (a b : ℕ) (p : List ℕ) : ∀ r, (polyPow r a b p).length = p.length + r
  | 0 => rfl
  | r + 1 => by
      change (polyStep a b (polyPow r a b p)).length = _
      rw [polyStep_length, polyPow_length a b p r]
      omega

theorem selectionNum_length (u j n w : ℕ) (hw : w ≤ n) :
    (selectionNum u j n w).1.length = n + 1 := by
  unfold selectionNum
  dsimp only
  rw [polyPow_length, polyPow_length]
  simp only [List.length_cons, List.length_nil]
  omega

def Admitted (q j : Nat) (s : Mix.State) (tm : ExactRawTerm) : Prop :=
  ∃ t l : Nat, tm.1 = t+l ∧ tm.2.1 < 3 ∧ l ≤ s.h ∧
    s.k+s.x+s.y+s.h+t ≤ min q 9 ∧ s.k+t+l ≤ 8 ∧ t+l ≤ 4 ∧
    endpoint q j s t l tm.2.2.1

theorem admitted (q u : Nat) (R : Nat → Nat → Nat → Nat)
    (Q : Nat → List (Nat × Nat × Nat)) (j : Nat) (s : Mix.State)
    (hs : Mix.count s ≤ q) :
    ∀ tm ∈ (rawOffersExact q u R Q j s).2, Admitted q j s tm := by
  unfold Mix.count at hs
  have hlen := selectionNum_length u j (q - s.k - s.x - s.y - s.h) s.w (by omega)
  intro tm htm
  unfold rawOffersExact at htm
  dsimp only at htm
  rw [List.mem_reverse] at htm
  revert tm
  refine foldl_count_inv (fun t (st : ℕ × List ExactRawTerm) =>
    ∀ tm ∈ st.2, Admitted q j s tm) _
    (fun a z => by
      try dsimp only
      by_cases hz : z = 0
      · rw [if_pos hz]
      · rw [if_neg hz]) (q - s.k - s.x - s.y - s.h + 1) ?_ _ 0 (0, [])
    (by rw [hlen]; omega) (by intro tm h; simp at h)
  intro t st z ht hst
  try dsimp only
  by_cases hz : z = 0
  · rw [if_pos hz]; exact hst
  · rw [if_neg hz]
    refine foldl_inv_mem (fun da : ℕ × List ExactRawTerm =>
      ∀ tm ∈ da.2, Admitted q j s tm) _ _ _ hst ?_
    intro da l hl hda
    rw [List.mem_range] at hl
    try dsimp only
    by_cases hc : s.k + (t + l) > 8 ∨ t + l > 4 ∨ q - (q - s.k - s.x - s.y - s.h) + t > 9
    · rw [if_pos hc]; exact hda
    · rw [if_neg hc]
      have hm : t + l ≤ 4 := by omega
      have hkm : s.k + (t + l) ≤ q := by omega
      refine foldl_inv_mem (fun a : List ExactRawTerm =>
        ∀ tm ∈ a, Admitted q j s tm) _ _ _ hda ?_
      intro a1 rw0 hrw0 ha1
      try dsimp only
      have hrole : rw0.1 < 3 ∧ (rw0.1 = 1 → t + l = 1) := by
        by_cases ht1 : t = 1 ∧ l = 0
        · rw [if_pos ht1] at hrw0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrw0
          rcases hrw0 with rfl | rfl
          · exact ⟨by simp, fun h => by simp at h⟩
          · exact ⟨by simp, fun _ => by omega⟩
        · rw [if_neg ht1] at hrw0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrw0
          subst hrw0
          by_cases hl1 : l = 1 <;> simp [hl1]
      by_cases h0 : rw0.2.1 = 0
      · rw [if_pos h0]; exact ha1
      · rw [if_neg h0]
        refine foldl_inv_mem (fun a : List ExactRawTerm =>
          ∀ tm ∈ a, Admitted q j s tm) _ _ _ ha1 ?_
        intro a2 ch hch ha2
        have fresh : l ≤ s.h := by omega
        have cap : s.k+s.x+s.y+s.h+t ≤ min q 9 := by omega
        have live : s.k+t+l ≤ 8 := by omega
        have hw : endpoint q j s t l ch.1 := by
          have lim := room_le q s t l fresh cap
          unfold endpoint
          unfold room at lim ⊢
          split at hch
          · rename_i cond
            rw [if_pos (show 3 ≤ j ∧ j ≤ 9 by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
            rcases hch with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
            subst ch
            dsimp only
            split <;> omega
        try dsimp only
        by_cases h1 : ch.2.1 = 0
        · rw [if_pos h1]; exact ha2
        · rw [if_neg h1]
          refine foldl_inv_mem (fun a : List ExactRawTerm =>
            ∀ tm ∈ a, Admitted q j s tm) _ _ _
            ha2 ?_
          intro a3 mx _ ha3
          try dsimp only
          by_cases h2 : mx.2.1 = 0
          · rw [if_pos h2]; exact ha3
          · rw [if_neg h2]
            intro tm htm
            rcases List.mem_cons.mp htm with rfl | htm
            · exact ⟨t,l,rfl,hrole.1,fresh,cap,live,hm,hw⟩
            · exact ha3 tm htm

theorem valid (q u : Nat) : OffersOK q (O q u) := by
  intro j hj s hs
  unfold O exactOffersOf
  dsimp only
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro it hit
  obtain ⟨tm,htm,rfl⟩ := List.mem_map.mp hit
  obtain ⟨t,l,eq,hr,fresh,cap,live,small,hw⟩ :=
    admitted q u _ _ j s (hs.count_le.trans (min_le_left _ _)) tm htm
  unfold mkExactItemOf
  dsimp only
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  dsimp only
  rw [eq] at he ⊢
  exact ⟨edge_ok proposed q j s t l _ (shapeOf u j) _ hs hj fresh cap live small hw hr e he,
    edgeVec_nonneg e⟩

theorem model (k : Fin 3) (q : Nat) :
    Model q (roundOffers (O q (Event.width k))) (G q)
      (CstPhysV2 k q (O q (Event.width k))) :=
  physical k q (valid q _)

#print axioms foldl_inv_mem
#print axioms foldl_count_inv
#print axioms polyStep_length
#print axioms polyPow_length
#print axioms selectionNum_length
#print axioms admitted
#print axioms valid
#print axioms model
end
end Uniform2754.ChainDetailed.Product.Generated
