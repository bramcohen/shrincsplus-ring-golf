import Uniform2752FinalPProductRootCostV1N

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical
noncomputable section
namespace StepsR
namespace Narrow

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

/-- Every term of `rawOffersExact` has `m ≤ 4`, `role < 3`, `k + m ≤ q` and `role = 1 → m = 1`
    (for states with `Mix.count s ≤ q`). -/
theorem rawOffersExact_terms_bound (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ)
    (quota : ℕ → List (ℕ × ℕ × ℕ)) (j : ℕ) (s : Mix.State) (hs : Mix.count s ≤ q) :
    ∀ tm ∈ (rawOffersExact q u rad quota j s).2,
      tm.1 ≤ 4 ∧ tm.2.1 < 3 ∧ s.k + tm.1 ≤ q ∧ (tm.2.1 = 1 → tm.1 = 1) := by
  unfold Mix.count at hs
  have hlen := selectionNum_length u j (q - s.k - s.x - s.y - s.h) s.w (by omega)
  intro tm htm
  unfold rawOffersExact at htm
  dsimp only at htm
  rw [List.mem_reverse] at htm
  revert tm
  refine foldl_count_inv (fun t (st : ℕ × List ExactRawTerm) =>
    ∀ tm ∈ st.2, tm.1 ≤ 4 ∧ tm.2.1 < 3 ∧ s.k + tm.1 ≤ q ∧ (tm.2.1 = 1 → tm.1 = 1)) _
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
      ∀ tm ∈ da.2, tm.1 ≤ 4 ∧ tm.2.1 < 3 ∧ s.k + tm.1 ≤ q ∧ (tm.2.1 = 1 → tm.1 = 1)) _ _ _ hst ?_
    intro da l hl hda
    rw [List.mem_range] at hl
    try dsimp only
    by_cases hc : s.k + (t + l) > 8 ∨ t + l > 4 ∨ q - (q - s.k - s.x - s.y - s.h) + t > 9
    · rw [if_pos hc]; exact hda
    · rw [if_neg hc]
      have hm : t + l ≤ 4 := by omega
      have hkm : s.k + (t + l) ≤ q := by omega
      refine foldl_inv_mem (fun a : List ExactRawTerm =>
        ∀ tm ∈ a, tm.1 ≤ 4 ∧ tm.2.1 < 3 ∧ s.k + tm.1 ≤ q ∧ (tm.2.1 = 1 → tm.1 = 1)) _ _ _ hda ?_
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
          ∀ tm ∈ a, tm.1 ≤ 4 ∧ tm.2.1 < 3 ∧ s.k + tm.1 ≤ q ∧ (tm.2.1 = 1 → tm.1 = 1)) _ _ _ ha1 ?_
        intro a2 ch _ ha2
        try dsimp only
        by_cases h1 : ch.2.1 = 0
        · rw [if_pos h1]; exact ha2
        · rw [if_neg h1]
          refine foldl_inv_mem (fun a : List ExactRawTerm =>
            ∀ tm ∈ a, tm.1 ≤ 4 ∧ tm.2.1 < 3 ∧ s.k + tm.1 ≤ q ∧ (tm.2.1 = 1 → tm.1 = 1)) _ _ _
            ha2 ?_
          intro a3 mx _ ha3
          try dsimp only
          by_cases h2 : mx.2.1 = 0
          · rw [if_pos h2]; exact ha3
          · rw [if_neg h2]
            intro tm htm
            rcases List.mem_cons.mp htm with rfl | htm
            · exact ⟨hm, hrole.1, hkm, hrole.2⟩
            · exact ha3 tm htm

/-- The `(6, 16)` edge type as the common edge type. -/
def edge6Conv (e : Cell6_16.CompactEdge) : CellCommon.CompactEdge :=
  ⟨e.a, e.b, e.totW, e.flatW, e.shifts⟩

/-- Computable comparison of the `(6, 16)` edge bank with `sharedEBank` on its index range. -/
def ebank6_16_check : Bool :=
  [0, 1, 4, 5].all fun sh => (List.range 3).all fun role => (List.range 7).all fun k =>
    (List.range 5).all fun m =>
      decide (k + m ≤ 6 → (role = 1 → m = 1) →
        (Cell6_16.eBank6_16.get (Cell6_16.groupIdx6 sh role k m)).map edge6Conv =
          sharedEBank.get (groupIdx sh role k m))

theorem ebank6_16_check_ok : ebank6_16_check = true := by decide +kernel

theorem ebank6_16_eq (sh : ℕ) (hsh : sh = 0 ∨ sh = 1 ∨ sh = 4 ∨ sh = 5) (role : ℕ)
    (hr : role < 3) (k : ℕ) (hk : k ≤ 6) (m : ℕ) (hm : m ≤ 4) (hkm : k + m ≤ 6)
    (h1 : role = 1 → m = 1) :
    (Cell6_16.eBank6_16.get (Cell6_16.groupIdx6 sh role k m)).map edge6Conv =
      sharedEBank.get (groupIdx sh role k m) := by
  have h := ebank6_16_check_ok
  unfold ebank6_16_check at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hsh' : sh ∈ [0, 1, 4, 5] := by
    rcases hsh with rfl | rfl | rfl | rfl <;> simp
  exact h sh hsh' role hr k (by omega) m (by omega) hkm h1

theorem edgeShiftSum6_eq : ∀ (l : List (ℕ × ℕ)) (ν : ℕ),
    Cell6_16.edgeShiftSum l ν = CellCommon.edgeShiftSum l ν
  | [], _ => rfl
  | p :: rest, ν => by
      unfold Cell6_16.edgeShiftSum CellCommon.edgeShiftSum
      rw [edgeShiftSum6_eq rest ν]

theorem edgeVec6_eq (e : Cell6_16.CompactEdge) :
    Cell6_16.edgeVec e = CellCommon.edgeVec (edge6Conv e) := by
  funext ν
  cases ν with
  | zero => rfl
  | succ ν =>
      show ((Cell6_16.edgeShiftSum e.shifts ν : ℕ) : ℚ) =
        ((CellCommon.edgeShiftSum (edge6Conv e).shifts ν : ℕ) : ℚ)
      rw [edgeShiftSum6_eq]
      rfl

theorem shapeOf6_16_eq (j : ℕ) : Cell6_16.shapeOf6_16 j = shapeOf 16 j := by
  unfold Cell6_16.shapeOf6_16 shapeOf
  split_ifs <;> simp_all

theorem shapeOf_16_mem (j : ℕ) : shapeOf 16 j = 0 ∨ shapeOf 16 j = 1 ∨ shapeOf 16 j = 4 ∨
    shapeOf 16 j = 5 := by
  unfold shapeOf
  split_ifs <;> simp_all

theorem alpha6_16_eq (j : ℕ) : Cell6_16.alpha6_16 j = alphaOf 16 j := by
  unfold Cell6_16.alpha6_16 alphaOf
  split_ifs <;> rfl

theorem polyPow6_eq : Cell6_16.polyPow = CellCommon.polyPow := rfl

theorem selectionNum6_16_eq (j n w : ℕ) :
    Cell6_16.selectionNum6_16 j n w = selectionNum 16 j n w := by
  unfold Cell6_16.selectionNum6_16 selectionNum
  rw [alpha6_16_eq, polyPow6_eq]

theorem rawOffersExact6_16_eq (j : ℕ) (s : Mix.State) :
    Cell6_16.rawOffersExact6_16 j s =
      rawOffersExact 6 16 Cell6_16.rad6_16 Cell6_16.quota6_16 j s := by
  unfold Cell6_16.rawOffersExact6_16 rawOffersExact
  simp only [selectionNum6_16_eq, alpha6_16_eq]
  rfl

theorem mkExactItem6_16_eq (sh : ℕ) (hsh : sh = 0 ∨ sh = 1 ∨ sh = 4 ∨ sh = 5)
    (s : Mix.State) (hk : s.k ≤ 6) (tm : ExactRawTerm) (hm : tm.1 ≤ 4) (hr : tm.2.1 < 3)
    (hkm : s.k + tm.1 ≤ 6) (h1 : tm.2.1 = 1 → tm.1 = 1) :
    Cell6_16.mkExactItem6_16 sh s tm = mkExactItemOf sharedEBank sh s tm := by
  unfold Cell6_16.mkExactItem6_16 mkExactItemOf Cell6_16.rankGroup6_16
  rw [← ebank6_16_eq sh hsh tm.2.1 hr s.k hk tm.1 hm hkm h1, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, edgeVec6_eq]
  rfl

theorem Oe6_16_pay_eq (j : ℕ) (s : Mix.State) :
    Cell6_16.Oe6_16.exactPayment j s =
      (exactOffersOf 6 16 Cell6_16.rad6_16 Cell6_16.quota6_16 sharedEBank).exactPayment j s := by
  unfold Cell6_16.Oe6_16 exactOffersOf
  dsimp only
  rw [rawOffersExact6_16_eq]

theorem Oe6_16_items_eq (j : ℕ) (s : Mix.State) (hs : Supported 6 j s) :
    Cell6_16.Oe6_16.exactItems j s =
      (exactOffersOf 6 16 Cell6_16.rad6_16 Cell6_16.quota6_16 sharedEBank).exactItems j s := by
  unfold Cell6_16.Oe6_16 exactOffersOf
  dsimp only
  rw [rawOffersExact6_16_eq, shapeOf6_16_eq]
  refine List.map_congr_left fun tm htm => ?_
  have hb := rawOffersExact_terms_bound 6 16 Cell6_16.rad6_16 Cell6_16.quota6_16 j s
    (hs.count_le.trans (min_le_left _ _)) tm htm
  have hk : s.k ≤ 6 := hs.2.1.trans (min_le_left _ _)
  exact mkExactItem6_16_eq _ (shapeOf_16_mem j) s hk tm hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

theorem quota6_16_ok : checkQuotaTable 16 6 Cell6_16.quota6_16 = true := by decide +kernel

variable [Fact (RankStepHoldsNarrow sharedEBank)]

theorem rootCostV_6_16 : Columns.RootCostV 0 ⟨5, by decide⟩ := by
  have hP : productExactOffers 0 ⟨5, by decide⟩ = Cell6_16.Oe6_16 := rfl
  have hR : productRad 0 ⟨5, by decide⟩ = Cell6_16.rad6_16 := rfl
  have hW : Event.width (0 : Fin 3) = 16 := rfl
  have hq : (⟨5, by decide⟩ : Fin 28).val + 1 = 6 := rfl
  refine rootCostV_of_quota_supported 0 ⟨5, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell6_16.quota6_16 ?_ ?_ ?_ ?_
  · rw [hW, hq]; exact quota6_16_ok
  · intro j _ s _
    rw [hP, hR, hW, hq]
    exact Oe6_16_pay_eq j s
  · intro j _ s hs
    rw [hP, hR, hW, hq]
    exact Oe6_16_items_eq j s hs
  · intro s hs r hr
    exact (Cell6_16.G6_16_supported hs r hr).symm.le

#print axioms foldl_inv_mem
#print axioms foldl_count_inv
#print axioms selectionNum_length
#print axioms rawOffersExact_terms_bound
#print axioms ebank6_16_check_ok
#print axioms ebank6_16_eq
#print axioms rawOffersExact6_16_eq
#print axioms Oe6_16_pay_eq
#print axioms Oe6_16_items_eq
#print axioms quota6_16_ok
#print axioms rootCostV_6_16

#print axioms polyStep_length
#print axioms polyPow_length
#print axioms edge6Conv
#print axioms ebank6_16_check
#print axioms edgeShiftSum6_eq
#print axioms edgeVec6_eq
#print axioms shapeOf6_16_eq
#print axioms shapeOf_16_mem
#print axioms alpha6_16_eq
#print axioms polyPow6_eq
#print axioms selectionNum6_16_eq
#print axioms mkExactItem6_16_eq
end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
